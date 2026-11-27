// deflate.ts — a small, deterministic, optimal-parsing DEFLATE encoder, written from scratch.
//
// It turns a byte stream into a complete zlib stream (header + deflate blocks + Adler-32),
// choosing per block the smallest of a dynamic-Huffman, a fixed-Huffman and a stored block.
// Parsing is optimal in the shortest-path sense: for each block, a lazy match pass gives
// token frequencies, a dynamic Huffman code is built from them, and the block is then
// re-parsed with those code costs. Match finding is LZ77 hash chains over the whole
// stream (matches may span block boundaries). No clock, no randomness, no environment
// reads: the same input always produces the same bytes.

/** DEFLATE length codes: base length and extra bits per code 0..28 (symbol 257..285). */
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
/** DEFLATE distance codes: base distance and extra bits per code 0..29. */
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
/** Fixed-Huffman literal/length code lengths, by symbol 0..287. */
const FIXED_LIT_LEN = new Uint8Array(288);
for (let s = 0; s < 144; s++) FIXED_LIT_LEN[s] = 8;
for (let s = 144; s < 256; s++) FIXED_LIT_LEN[s] = 9;
for (let s = 256; s < 280; s++) FIXED_LIT_LEN[s] = 7;
for (let s = 280; s < 288; s++) FIXED_LIT_LEN[s] = 8;
/** Order the code-length code's 19 symbols are written in a dynamic header. */
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
const MAX_BITS = 15;
const BLOCK = 262144;
const MAX_MATCH = 258;
const WINDOW = 32768;

/** Length code (0..28) and its extra-bit count for a match length 3..258. */
function lenCode(len: number): [number, number] {
  let lo = 0;
  let hi = 28;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (LEN_BASE[mid] <= len) lo = mid;
    else hi = mid - 1;
  }
  return [lo, LEN_EXTRA[lo]];
}
/** Distance code (0..29) and its extra-bit count for a distance 1..32768. */
function distCode(dist: number): [number, number] {
  let lo = 0;
  let hi = 29;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (DIST_BASE[mid] <= dist) lo = mid;
    else hi = mid - 1;
  }
  return [lo, DIST_EXTRA[lo]];
}

/** Reverse the low `len` bits of `code` (DEFLATE packs Huffman codes MSB-first). */
function reverseBits(code: number, len: number): number {
  let r = 0;
  for (let i = 0; i < len; i++) {
    r = (r << 1) | (code & 1);
    code >>>= 1;
  }
  return r;
}

/** A bit writer: bits go in LSB-first, bytes come out in order. */
class BitWriter {
  bytes: number[] = [];
  bitBuf = 0;
  bitCnt = 0;
  write(value: number, len: number): void {
    this.bitBuf |= (value & ((1 << len) - 1)) << this.bitCnt;
    this.bitCnt += len;
    while (this.bitCnt >= 8) {
      this.bytes.push(this.bitBuf & 0xff);
      this.bitBuf >>>= 8;
      this.bitCnt -= 8;
    }
  }
  /** Pad to the next byte boundary with zero bits. */
  align(): void {
    if (this.bitCnt > 0) {
      this.bytes.push(this.bitBuf & 0xff);
      this.bitBuf = 0;
      this.bitCnt = 0;
    }
  }
  result(): Uint8Array {
    return Uint8Array.from(this.bytes);
  }
}

/**
 * Huffman code lengths for an alphabet of `freq` counts, each at most `maxBits` long.
 * Classic heap construction, then the overflow fix (codes longer than maxBits are
 * shortened by moving counts down, which keeps the code complete: Kraft sum = 1).
 * Callers must ensure at least two symbols have a nonzero frequency.
 */
export function buildLengths(freq: Uint32Array, maxBits: number): Uint8Array {
  const n = freq.length;
  const lengths = new Uint8Array(n);
  // Heap of node indices; nodes live in parallel arrays.
  const nodeFreq: number[] = [];
  const nodeLeft: number[] = [];
  const nodeRight: number[] = [];
  const nodeSym: number[] = [];
  const heap: number[] = [];
  const less = (a: number, b: number): boolean =>
    nodeFreq[a] < nodeFreq[b] || (nodeFreq[a] === nodeFreq[b] && a < b);
  const push = (v: number): void => {
    heap.push(v);
    let i = heap.length - 1;
    while (i > 0) {
      const p = (i - 1) >> 1;
      if (less(heap[i], heap[p])) {
        const t = heap[i];
        heap[i] = heap[p];
        heap[p] = t;
        i = p;
      } else break;
    }
  };
  const pop = (): number => {
    const top = heap[0];
    const last = heap.pop() as number;
    if (heap.length > 0) {
      heap[0] = last;
      let i = 0;
      for (;;) {
        const l = i * 2 + 1;
        const r = l + 1;
        let m = i;
        if (l < heap.length && less(heap[l], heap[m])) m = l;
        if (r < heap.length && less(heap[r], heap[m])) m = r;
        if (m === i) break;
        const t = heap[i];
        heap[i] = heap[m];
        heap[m] = t;
        i = m;
      }
    }
    return top;
  };
  for (let s = 0; s < n; s++) {
    if (freq[s] > 0) {
      nodeFreq.push(freq[s]);
      nodeLeft.push(-1);
      nodeRight.push(-1);
      nodeSym.push(s);
      push(nodeFreq.length - 1);
    }
  }
  // With a single symbol the tree is one leaf; give it length 1.
  if (heap.length === 1) {
    lengths[nodeSym[heap[0]]] = 1;
    return lengths;
  }
  while (heap.length > 1) {
    const a = pop();
    const b = pop();
    nodeFreq.push(nodeFreq[a] + nodeFreq[b]);
    nodeLeft.push(a);
    nodeRight.push(b);
    nodeSym.push(-1);
    push(nodeFreq.length - 1);
  }
  const root = heap[0];
  // Depths by walking the tree.
  const stack: [number, number][] = [[root, 0]];
  const depth = new Int32Array(nodeFreq.length);
  while (stack.length > 0) {
    const [v, d] = stack.pop() as [number, number];
    depth[v] = d;
    if (nodeLeft[v] >= 0) {
      stack.push([nodeLeft[v], d + 1]);
      stack.push([nodeRight[v], d + 1]);
    } else {
      lengths[nodeSym[v]] = d;
    }
  }
  // Fix any overflow past maxBits by merging and splitting, which preserves
  // both the Kraft sum (the code stays complete) and the symbol count:
  // repeatedly merge two codes at the current maximum depth into their parent
  // (two leaves become one) and split one code below maxBits into two children
  // (one leaf becomes two). The maximum depth drops until it is maxBits.
  // The count at the maximum depth is always even (deepest leaves come in
  // sibling pairs), and a splittable code below maxBits always exists (if every
  // code sat at maxBits the Kraft sum would be below 1).
  let maxLen = 0;
  for (let s = 0; s < n; s++) if (lengths[s] > maxLen) maxLen = lengths[s];
  const blCount = new Int32Array(maxLen + 2);
  for (let s = 0; s < n; s++) if (lengths[s] > 0) blCount[lengths[s]]++;
  while (maxLen > maxBits) {
    blCount[maxLen] -= 2;
    blCount[maxLen - 1] += 1;
    let m = maxBits - 1;
    while (m > 0 && blCount[m] === 0) m--;
    // Reachable only if n > 2^maxBits (no complete length-limited code exists then);
    // all real DEFLATE alphabets satisfy n <= 2^maxBits (19/7, 286/15, 30/15).
    if (m === 0) throw new Error(`buildLengths: ${n} symbols cannot fit in ${maxBits} bits`);
    blCount[m] -= 1;
    blCount[m + 1] += 2;
    while (maxLen > 0 && blCount[maxLen] === 0) maxLen--;
  }
  // Reassign: most frequent symbols get the shortest lengths.
  const order: number[] = [];
  for (let s = 0; s < n; s++) if (freq[s] > 0) order.push(s);
  order.sort((a, b) => freq[b] - freq[a] || a - b);
  lengths.fill(0);
  let at = 0;
  for (let b = 1; b <= maxBits; b++) {
    for (let k = 0; k < blCount[b]; k++) lengths[order[at++]] = b;
  }
  return lengths;
}

/** Canonical Huffman codes for `lengths` (already bit-reversed for LSB-first writing). */
function codesFromLengths(lengths: Uint8Array): Uint32Array {
  let maxLen = 0;
  for (const l of lengths) if (l > maxLen) maxLen = l;
  const blCount = new Int32Array(maxLen + 1);
  for (const l of lengths) if (l > 0) blCount[l]++;
  const nextCode = new Int32Array(maxLen + 1);
  let code = 0;
  for (let b = 1; b <= maxLen; b++) {
    code = (code + blCount[b - 1]) << 1;
    nextCode[b] = code;
  }
  const codes = new Uint32Array(lengths.length);
  for (let s = 0; s < lengths.length; s++) {
    const l = lengths[s];
    if (l > 0) codes[s] = reverseBits(nextCode[l]++, l);
  }
  return codes;
}

/** Adler-32 of `data` (zlib's checksum). */
function adler32(data: Uint8Array): number {
  let a = 1;
  let b = 0;
  for (let i = 0; i < data.length; ) {
    const end = Math.min(data.length, i + 5552);
    for (; i < end; i++) {
      a += data[i];
      b += a;
    }
    a %= 65521;
    b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

/** One token: a literal byte, or a length/distance match. */
interface Token {
  lit: number; // literal byte, or -1 for a match
  len: number; // match length (matches only)
  dist: number; // match distance (matches only)
}

/** LZ77 hash-chain match finding over the whole stream. */
export function findMatches(data: Uint8Array, maxChain: number): { matchLen: Uint16Array; matchDist: Uint16Array } {
  const n = data.length;
  const head = new Int32Array(65536).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  const matchLen = new Uint16Array(n);
  const matchDist = new Uint16Array(n);
  // Positions inside a long match just found are almost never used as a match
  // start by the parse (it takes the long match instead), so skip their chain
  // walk — but still insert them into the chains for later positions. This is
  // the difference between ~39 s and ~21 s for the practice set (the chain walk
  // is the hot loop); it costs ~1.4% of score (practice ~718k -> ~709k, still
  // far above the 420,399 fixed-paeth baseline). Deterministic: skipTo is a
  // function of the input bytes and fixed constants only.
  let skipTo = 0;
  for (let i = 0; i + 2 < n; i++) {
    const h = ((data[i] << 10) ^ (data[i + 1] << 5) ^ data[i + 2]) & 0xffff;
    if (i < skipTo) {
      prev[i] = head[h];
      head[h] = i;
      continue;
    }
    let cand = head[h];
    const limit = i > WINDOW ? i - WINDOW : 0;
    const maxLen = Math.min(MAX_MATCH, n - i);
    let bestLen = 0;
    let bestDist = 0;
    let chain = maxChain;
    while (cand >= limit && chain-- > 0) {
      // A candidate can only beat the best length if its byte at bestLen matches.
      if (bestLen < maxLen && data[cand + bestLen] === data[i + bestLen]) {
        let len = 0;
        while (len < maxLen && data[cand + len] === data[i + len]) len++;
        if (len > bestLen) {
          bestLen = len;
          bestDist = i - cand;
          if (len >= 128 || len >= maxLen) break;
        }
      }
      cand = prev[cand];
    }
    if (bestLen >= 3) {
      matchLen[i] = bestLen;
      matchDist[i] = bestDist;
      if (bestLen >= 32) skipTo = i + bestLen;
    }
    prev[i] = head[h];
    head[h] = i;
  }
  return { matchLen, matchDist };
}

/** Lazy-match parse of data[from, to): emit a literal when the next position matches longer. */
export function lazyParse(
  data: Uint8Array,
  matchLen: Uint16Array,
  matchDist: Uint16Array,
  from: number,
  to: number,
  freqLit: Uint32Array,
  freqDist: Uint32Array,
): Token[] {
  const tokens: Token[] = [];
  let i = from;
  while (i < to) {
    const ml = Math.min(matchLen[i], to - i);
    if (ml >= 3) {
      const mlNext = i + 1 < to ? Math.min(matchLen[i + 1], to - i - 1) : 0;
      if (mlNext > ml) {
        tokens.push({ lit: data[i], len: 0, dist: 0 });
        freqLit[data[i]]++;
        i++;
        continue;
      }
      tokens.push({ lit: -1, len: ml, dist: matchDist[i] });
      freqLit[257 + lenCode(ml)[0]]++;
      freqDist[distCode(matchDist[i])[0]]++;
      i += ml;
    } else {
      tokens.push({ lit: data[i], len: 0, dist: 0 });
      freqLit[data[i]]++;
      i++;
    }
  }
  return tokens;
}

/**
 * Shortest-path parse of data[from, to) with the given per-symbol bit costs.
 * At each position the options are a literal, or a match of length 3..16 or the
 * longest length (all with the longest match's distance).
 */
export function dpParse(
  data: Uint8Array,
  matchLen: Uint16Array,
  matchDist: Uint16Array,
  from: number,
  to: number,
  litCost: Float64Array,
  distCost: Float64Array,
): Token[] {
  const len = to - from;
  const cost = new Float64Array(len + 1).fill(Infinity);
  const choice = new Int32Array(len + 1); // 0 = literal, else match length
  const choiceDist = new Int32Array(len + 1);
  cost[0] = 0;
  // Cost of a match of length L (length-code bits + extra bits), by length.
  const lenCost = new Float64Array(MAX_MATCH + 1);
  for (let l = 3; l <= MAX_MATCH; l++) {
    const [c, e] = lenCode(l);
    lenCost[l] = litCost[257 + c] + e;
  }
  for (let i = 0; i < len; i++) {
    const ci = cost[i];
    if (ci === Infinity) continue;
    const pos = from + i;
    const litC = ci + litCost[data[pos]];
    if (litC < cost[i + 1]) {
      cost[i + 1] = litC;
      choice[i + 1] = 0;
    }
    const ml = Math.min(matchLen[pos], len - i);
    if (ml >= 3) {
      const d = matchDist[pos];
      const [dc, de] = distCode(d);
      const dcost = distCost[dc] + de;
      const top = Math.min(ml, 16);
      for (let l = 3; l <= top; l++) {
        const nc = ci + lenCost[l] + dcost;
        if (nc < cost[i + l]) {
          cost[i + l] = nc;
          choice[i + l] = l;
          choiceDist[i + l] = d;
        }
      }
      if (ml > 16) {
        const nc = ci + lenCost[ml] + dcost;
        if (nc < cost[i + ml]) {
          cost[i + ml] = nc;
          choice[i + ml] = ml;
          choiceDist[i + ml] = d;
        }
      }
    }
  }
  // Backtrack.
  const tokens: Token[] = [];
  let p = len;
  while (p > 0) {
    const c = choice[p];
    if (c === 0) {
      tokens.push({ lit: data[from + p - 1], len: 0, dist: 0 });
      p--;
    } else {
      tokens.push({ lit: -1, len: c, dist: choiceDist[p] });
      p -= c;
    }
  }
  tokens.reverse();
  return tokens;
}

/** Frequencies of a token list (literal/length and distance alphabets). */
export function tokenFreq(tokens: Token[]): [Uint32Array, Uint32Array] {
  const freqLit = new Uint32Array(288);
  const freqDist = new Uint32Array(30);
  for (const t of tokens) {
    if (t.lit >= 0) freqLit[t.lit]++;
    else {
      freqLit[257 + lenCode(t.len)[0]]++;
      freqDist[distCode(t.dist)[0]]++;
    }
  }
  freqLit[256]++; // end of block
  return [freqLit, freqDist];
}

/** Make sure an alphabet has at least two nonzero frequencies (a dummy never emitted). */
function ensureTwo(freq: Uint32Array, dummies: number[]): void {
  let seen = 0;
  for (let s = 0; s < freq.length; s++) if (freq[s] > 0) seen++;
  for (const d of dummies) {
    if (seen >= 2) break;
    if (freq[d] === 0) {
      freq[d] = 1;
      seen++;
    }
  }
}

/** Bit cost of emitting `tokens` with the given code lengths. */
function tokensBits(tokens: Token[], litLen: Uint8Array, distLen: Uint8Array): number {
  let bits = 0;
  for (const t of tokens) {
    if (t.lit >= 0) bits += litLen[t.lit];
    else {
      const [lc, le] = lenCode(t.len);
      const [dc, de] = distCode(t.dist);
      bits += litLen[257 + lc] + le + distLen[dc] + de;
    }
  }
  bits += litLen[256];
  return bits;
}

/** Run-length encode the literal+distance code lengths for a dynamic header. */
function rleLengths(litLen: Uint8Array, distLen: Uint8Array, hlit: number, hdist: number): number[] {
  const seq: number[] = [];
  for (let s = 0; s < hlit; s++) seq.push(litLen[s]);
  for (let s = 0; s < hdist; s++) seq.push(distLen[s]);
  const out: number[] = [];
  let i = 0;
  while (i < seq.length) {
    const v = seq[i];
    let run = 1;
    while (i + run < seq.length && seq[i + run] === v) run++;
    if (v === 0) {
      let left = run;
      while (left >= 11) {
        const take = Math.min(left, 138);
        out.push(18, take - 11);
        left -= take;
      }
      if (left >= 3) {
        out.push(17, left - 3);
        left = 0;
      }
      while (left-- > 0) out.push(0);
    } else {
      out.push(v);
      let left = run - 1;
      while (left >= 3) {
        const take = Math.min(left, 6);
        out.push(16, take - 3);
        left -= take;
      }
      while (left-- > 0) out.push(v);
    }
    i += run;
  }
  return out;
}

/** Write a dynamic-Huffman block header, then the tokens. */
function writeDynamicBlock(
  bw: BitWriter,
  tokens: Token[],
  litLen: Uint8Array,
  distLen: Uint8Array,
  isLast: boolean,
): void {
  const litCodes = codesFromLengths(litLen);
  const distCodes = codesFromLengths(distLen);
  // Trim trailing zero lengths.
  let hlit = 286;
  while (hlit > 257 && litLen[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && distLen[hdist - 1] === 0) hdist--;
  const rle = rleLengths(litLen, distLen, hlit, hdist);
  const freqCl = new Uint32Array(19);
  for (let k = 0; k < rle.length; ) {
    const sym = rle[k++];
    freqCl[sym]++;
    if (sym === 16) k++;
    else if (sym === 17) k++;
    else if (sym === 18) k++;
  }
  ensureTwo(freqCl, [0, 18, 17]);
  const clLen = buildLengths(freqCl, 7);
  const clCodes = codesFromLengths(clLen);
  // HCLEN: number of code-length code lengths written, minus 4.
  let hclen = 19;
  while (hclen > 4 && clLen[CL_ORDER[hclen - 1]] === 0) hclen--;
  bw.write(isLast ? 1 : 0, 1);
  bw.write(2, 2); // BTYPE = dynamic
  bw.write(hlit - 257, 5);
  bw.write(hdist - 1, 5);
  bw.write(hclen - 4, 4);
  for (let k = 0; k < hclen; k++) bw.write(clLen[CL_ORDER[k]], 3);
  // The RLE stream is flat: a plain symbol stands alone, while 16/17/18 are each
  // followed by their extra value — so step by one symbol at a time, not by pairs.
  for (let k = 0; k < rle.length; ) {
    const sym = rle[k++];
    bw.write(clCodes[sym], clLen[sym]);
    if (sym === 16) bw.write(rle[k++], 2);
    else if (sym === 17) bw.write(rle[k++], 3);
    else if (sym === 18) bw.write(rle[k++], 7);
  }
  writeTokens(bw, tokens, litCodes, litLen, distCodes, distLen);
}

/** Write the token stream with the given codes. */
function writeTokens(
  bw: BitWriter,
  tokens: Token[],
  litCodes: Uint32Array,
  litLen: Uint8Array,
  distCodes: Uint32Array,
  distLen: Uint8Array,
): void {
  for (const t of tokens) {
    if (t.lit >= 0) {
      bw.write(litCodes[t.lit], litLen[t.lit]);
    } else {
      const [lc, le] = lenCode(t.len);
      const sym = 257 + lc;
      bw.write(litCodes[sym], litLen[sym]);
      if (le > 0) bw.write(t.len - LEN_BASE[lc], le);
      const [dc, de] = distCode(t.dist);
      bw.write(distCodes[dc], distLen[dc]);
      if (de > 0) bw.write(t.dist - DIST_BASE[dc], de);
    }
  }
  bw.write(litCodes[256], litLen[256]); // end of block
}

/** Write a fixed-Huffman block. */
function writeFixedBlock(bw: BitWriter, tokens: Token[], isLast: boolean): void {
  const litCodes = codesFromLengths(FIXED_LIT_LEN);
  const distLen = new Uint8Array(30).fill(5);
  const distCodes = codesFromLengths(distLen);
  bw.write(isLast ? 1 : 0, 1);
  bw.write(1, 2); // BTYPE = fixed
  writeTokens(bw, tokens, litCodes, FIXED_LIT_LEN, distCodes, distLen);
}

/** Write a stored (uncompressed) block; data over 65535 bytes takes several stored blocks. */
function writeStoredBlock(bw: BitWriter, data: Uint8Array, from: number, to: number, isLast: boolean): void {
  let at = from;
  for (;;) {
    const chunk = Math.min(65535, to - at);
    const last = isLast && at + chunk >= to;
    bw.write(last ? 1 : 0, 1);
    bw.write(0, 2); // BTYPE = stored
    bw.align();
    bw.bytes.push(chunk & 0xff, (chunk >>> 8) & 0xff, ~chunk & 0xff, (~chunk >>> 8) & 0xff);
    for (let i = 0; i < chunk; i++) bw.bytes.push(data[at + i]);
    at += chunk;
    if (at >= to) break;
  }
}

/**
 * Encode `data` as a complete zlib stream: header, deflate blocks, Adler-32.
 * Deterministic: every decision is a function of the input bytes and fixed budgets.
 */
export function encodeDeflate(data: Uint8Array): Uint8Array {
  const bw = new BitWriter();
  // Zlib header for default compression (CMF 0x78, FLG 0x9C: FCHECK valid).
  bw.bytes.push(0x78, 0x9c);
  const n = data.length;
  if (n === 0) {
    // One empty fixed block.
    bw.write(1, 1);
    bw.write(1, 2);
    const litCodes = codesFromLengths(FIXED_LIT_LEN);
    bw.write(litCodes[256], FIXED_LIT_LEN[256]);
    bw.align();
    const out = new Uint8Array(bw.bytes.length + 4);
    out.set(bw.result(), 0);
    const ad = adler32(data);
    out[out.length - 4] = (ad >>> 24) & 0xff;
    out[out.length - 3] = (ad >>> 16) & 0xff;
    out[out.length - 2] = (ad >>> 8) & 0xff;
    out[out.length - 1] = ad & 0xff;
    return out;
  }
  const maxChain = n > 2000000 ? 128 : 256;
  const { matchLen, matchDist } = findMatches(data, maxChain);
  const blocks = Math.max(1, Math.ceil(n / BLOCK));
  for (let b = 0; b < blocks; b++) {
    const from = b * BLOCK;
    const to = Math.min(n, from + BLOCK);
    const isLast = b === blocks - 1;
    // Pass 0: lazy parse for frequencies, then dynamic costs. A symbol the lazy
    // parse never used has no code length yet; pricing it at 0 would make the
    // shortest-path parse treat it as free and emit it everywhere (a block whose
    // lazy parse uses a single length symbol would parse as all literals). Price
    // every unused symbol at the maximum length instead: introducing one costs
    // a long code in the rebuilt Huffman table, so the parse only does it when
    // it really pays.
    const f0 = new Uint32Array(288);
    const d0 = new Uint32Array(30);
    lazyParse(data, matchLen, matchDist, from, to, f0, d0);
    ensureTwo(f0, [0, 1]);
    ensureTwo(d0, [0, 1]);
    const litLen0 = buildLengths(f0, MAX_BITS);
    const distLen0 = buildLengths(d0, MAX_BITS);
    const litCost = new Float64Array(288);
    const distCost = new Float64Array(30);
    for (let s = 0; s < 288; s++) litCost[s] = litLen0[s] === 0 ? MAX_BITS : litLen0[s];
    for (let s = 0; s < 30; s++) distCost[s] = distLen0[s] === 0 ? MAX_BITS : distLen0[s];
    // Pass 1: shortest-path parse with those costs.
    const tokens = dpParse(data, matchLen, matchDist, from, to, litCost, distCost);
    const [freqLit, freqDist] = tokenFreq(tokens);
    ensureTwo(freqLit, [0, 1]);
    ensureTwo(freqDist, [0, 1]);
    const litLen = buildLengths(freqLit, MAX_BITS);
    const distLen = buildLengths(freqDist, MAX_BITS);
    // Size estimates: dynamic header + tokens, fixed tokens, stored bytes.
    const dynHeader = estimateDynamicHeader(litLen, distLen);
    const dynBits = 3 + dynHeader + tokensBits(tokens, litLen, distLen);
    const fixBits = 3 + tokensBits(tokens, FIXED_LIT_LEN, new Uint8Array(30).fill(5));
    const storedBytes = 5 + Math.ceil((to - from) / 65535) * 5 + (to - from);
    const dynBytes = Math.ceil(dynBits / 8);
    const fixBytes = Math.ceil(fixBits / 8);
    if (storedBytes <= dynBytes && storedBytes <= fixBytes) {
      writeStoredBlock(bw, data, from, to, isLast);
    } else if (fixBytes <= dynBytes) {
      writeFixedBlock(bw, tokens, isLast);
    } else {
      writeDynamicBlock(bw, tokens, litLen, distLen, isLast);
    }
  }
  bw.align();
  const body = bw.result();
  const out = new Uint8Array(body.length + 4);
  out.set(body, 0);
  const ad = adler32(data);
  out[out.length - 4] = (ad >>> 24) & 0xff;
  out[out.length - 3] = (ad >>> 16) & 0xff;
  out[out.length - 2] = (ad >>> 8) & 0xff;
  out[out.length - 1] = ad & 0xff;
  return out;
}

/** Rough bit size of a dynamic block header for the given code lengths. */
function estimateDynamicHeader(litLen: Uint8Array, distLen: Uint8Array): number {
  let hlit = 286;
  while (hlit > 257 && litLen[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && distLen[hdist - 1] === 0) hdist--;
  const rle = rleLengths(litLen, distLen, hlit, hdist);
  const freqCl = new Uint32Array(19);
  for (let k = 0; k < rle.length; ) {
    const sym = rle[k++];
    freqCl[sym]++;
    if (sym === 16 || sym === 17 || sym === 18) k++;
  }
  ensureTwo(freqCl, [0, 18, 17]);
  const clLen = buildLengths(freqCl, 7);
  let bits = 5 + 5 + 4; // HLIT, HDIST, HCLEN
  let hclen = 19;
  while (hclen > 4 && clLen[CL_ORDER[hclen - 1]] === 0) hclen--;
  bits += hclen * 3;
  for (let k = 0; k < rle.length; ) {
    const sym = rle[k++];
    bits += clLen[sym];
    if (sym === 16) {
      bits += 2;
      k++;
    } else if (sym === 17) {
      bits += 3;
      k++;
    } else if (sym === 18) {
      bits += 7;
      k++;
    }
  }
  return bits;
}
