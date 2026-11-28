// png-squeeze-tiny: squeeze 1280x720 screenshots into the smallest lossless PNG.
// Entry for make.fun competition png-squeeze-01-run-20261127.
//
// Approach:
//  - Decode the stored RGBA input, analyse it (opaque? grey? at most 256 colours?
//    a single fully-transparent colour keyable by tRNS?).
//  - Try every lossless form the image can take (palette by count and by luminance,
//    grey / grey+alpha / RGB / RGBA, with a tRNS key where one exists) and every
//    filter plan (one fixed filter per row, the minimum-sum heuristic, the
//    fewest-distinct-pairs heuristic, and per-row brute force weighed by zlib),
//    screening each by zlib at level 6, then re-weighing the best two by the
//    entry's own deflate.
//  - Deflate with a lazy-matching LZ77 (hash chains, 32 KiB window) plus dynamic
//    Huffman codes; palette images also get an optimal-parse (shortest-path)
//    deflate pass, and the smaller stream wins.
//  - Deterministic: no clock, no randomness, no environment input; the same input
//    always writes the same bytes. Pure Node built-ins, no dependencies.
//
// SPDX-License-Identifier: MIT
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { deflateSync, inflateSync, constants } from 'node:zlib';

// ---------------------------------------------------------------------------
// PNG chunks, CRC32, Adler-32
// ---------------------------------------------------------------------------
const CRC_TABLE = (() => {
  const t = new Uint32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = (c & 1) ? (0xedb88320 ^ (c >>> 1)) : (c >>> 1);
    t[n] = c >>> 0;
  }
  return t;
})();

function crc32(buf) {
  let c = 0xffffffff;
  for (let i = 0; i < buf.length; i++) c = CRC_TABLE[(c ^ buf[i]) & 0xff] ^ (c >>> 8);
  return (c ^ 0xffffffff) >>> 0;
}

function adler32(buf) {
  let a = 1, b = 0;
  for (let i = 0; i < buf.length; i++) {
    a = (a + buf[i]) % 65521;
    b = (b + a) % 65521;
  }
  return ((b << 16) | a) >>> 0;
}

function chunk(type, data) {
  const out = new Uint8Array(12 + data.length);
  const dv = new DataView(out.buffer);
  dv.setUint32(0, data.length);
  for (let i = 0; i < 4; i++) out[4 + i] = type.charCodeAt(i);
  out.set(data, 8);
  dv.setUint32(8 + data.length, crc32(out.subarray(4, 8 + data.length)));
  return out;
}

function ihdrOf(width, height, colorType) {
  const d = new Uint8Array(13);
  const dv = new DataView(d.buffer);
  dv.setUint32(0, width);
  dv.setUint32(4, height);
  d[8] = 8; d[9] = colorType; d[10] = 0; d[11] = 0; d[12] = 0;
  return d;
}

function pngOf(chunks) {
  const head = new Uint8Array([137, 80, 78, 71, 13, 10, 26, 10]);
  const parts = [head, ...chunks.map(([t, d]) => chunk(t, d))];
  const total = parts.reduce((a, p) => a + p.length, 0);
  const out = new Uint8Array(total);
  let at = 0;
  for (const p of parts) { out.set(p, at); at += p.length; }
  return out;
}

// ---------------------------------------------------------------------------
// PNG decode: bit depth 8, non-interlaced, colour types 0, 2, 3, 4, 6.
// ---------------------------------------------------------------------------
const BPP = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

function decodePng(buf) {
  if (buf.length < 8 || buf[0] !== 137 || buf[1] !== 80) return { ok: false, why: 'not a PNG' };
  let pos = 8;
  let width = 0, height = 0, bitDepth = 0, colorType = 0, interlace = 0;
  let plte = null, trns = null;
  const idat = [];
  while (pos + 8 <= buf.length) {
    const len = (buf[pos] << 24) | (buf[pos + 1] << 16) | (buf[pos + 2] << 8) | buf[pos + 3];
    const type = String.fromCharCode(buf[pos + 4], buf[pos + 5], buf[pos + 6], buf[pos + 7]);
    const data = buf.subarray(pos + 8, pos + 8 + len);
    if (type === 'IHDR') {
      width = (data[0] << 24) | (data[1] << 16) | (data[2] << 8) | data[3];
      height = (data[4] << 24) | (data[5] << 16) | (data[6] << 8) | data[7];
      bitDepth = data[8]; colorType = data[9]; interlace = data[12];
    } else if (type === 'PLTE') plte = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') break;
    pos += 12 + len;
  }
  if (bitDepth !== 8 || interlace !== 0 || !(colorType in BPP)) return { ok: false, why: 'unsupported PNG form' };
  const bpp = BPP[colorType];
  const raw = inflateSync(Buffer.concat(idat.map((d) => Buffer.from(d))));
  const stride = width * bpp;
  const rgba = new Uint8Array(width * height * 4);
  let rp = 0;
  let prevSamples = null;
  for (let y = 0; y < height; y++) {
    const ft = raw[rp++];
    const row = raw.subarray(rp, rp + stride);
    rp += stride;
    const samples = new Uint8Array(stride);
    for (let x = 0; x < stride; x++) {
      const a = x >= bpp ? samples[x - bpp] : 0;
      const b = prevSamples ? prevSamples[x] : 0;
      const c = (x >= bpp && prevSamples) ? prevSamples[x - bpp] : 0;
      const v = row[x];
      let pred = 0;
      if (ft === 0) pred = 0;
      else if (ft === 1) pred = a;
      else if (ft === 2) pred = b;
      else if (ft === 3) pred = (a + b) >> 1;
      else if (ft === 4) {
        const p = a + b - c;
        const pa = Math.abs(p - a), pb = Math.abs(p - b), pc = Math.abs(p - c);
        pred = (pa <= pb && pa <= pc) ? a : (pb <= pc) ? b : c;
      } else return { ok: false, why: 'bad filter' };
      samples[x] = (v + pred) & 0xff;
    }
    prevSamples = samples;
    for (let i = 0; i < width; i++) {
      const o = (y * width + i) * 4;
      if (colorType === 6) {
        rgba[o] = samples[i * 4]; rgba[o + 1] = samples[i * 4 + 1];
        rgba[o + 2] = samples[i * 4 + 2]; rgba[o + 3] = samples[i * 4 + 3];
      } else if (colorType === 2) {
        rgba[o] = samples[i * 3]; rgba[o + 1] = samples[i * 3 + 1];
        rgba[o + 2] = samples[i * 3 + 2]; rgba[o + 3] = 255;
      } else if (colorType === 0) {
        rgba[o] = rgba[o + 1] = rgba[o + 2] = samples[i]; rgba[o + 3] = 255;
      } else if (colorType === 4) {
        rgba[o] = rgba[o + 1] = rgba[o + 2] = samples[i * 2]; rgba[o + 3] = samples[i * 2 + 1];
      } else if (colorType === 3) {
        const idx = samples[i];
        rgba[o] = plte[idx * 3]; rgba[o + 1] = plte[idx * 3 + 1]; rgba[o + 2] = plte[idx * 3 + 2];
        rgba[o + 3] = trns && idx < trns.length ? trns[idx] : 255;
      }
    }
  }
  return { ok: true, width, height, rgba };
}

// ---------------------------------------------------------------------------
// Image analysis: opaque? grey? colours (at most 256)? transparent key?
// ---------------------------------------------------------------------------
function analyse(rgba) {
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  let opaque = true, grey = true;
  const counts = new Map();
  let many = false;
  const first = new Map();
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else { counts.set(c, 1); first.set(c, i); }
      } else counts.set(c, k + 1);
    }
  }
  const colours = many ? null : [...counts.keys()].map((c) => {
    const b = new Uint8Array(Uint32Array.of(c).buffer);
    return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c), first: first.get(c) };
  });
  return { opaque, grey, colours };
}

// The one fully transparent value (grey or RGB) the image may key by tRNS
// instead of an alpha channel: every pixel opaque or that exact value at
// alpha 0, and no opaque pixel of the same value. Null when there is none.
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

// The image's samples in colour type ct (0, 2, 4 or 6) from its RGBA.
function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) { out[s] = rgba[d]; out[s + 1] = rgba[d + 3]; }
    else { out[s] = rgba[d]; out[s + 1] = rgba[d + 1]; out[s + 2] = rgba[d + 2]; }
  }
  return out;
}

// ---------------------------------------------------------------------------
// Palette forms and the forms an image can take.
// ---------------------------------------------------------------------------
function paletteForm(rgba, colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  const entries = [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0];
    plte[i * 3 + 1] = c.rgba[1];
    plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]);
  return { plte, trns, indices };
}

const FILTERS_PALETTE = [0];
const FILTERS_PALETTE_LUM = [0, 'minsum', 'brute'];
const FILTERS_CHANNELS = [0, 1, 2, 4, 'minsum', 'pairs', 'brute'];

// The forms the image can be written in, each with the filter choices it is
// screened with. A palette holds the image in a third of the bytes of RGB or
// less, so a non-grey palette image is never tried in RGB or RGBA form.
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    for (const [order, filters] of [['count', FILTERS_PALETTE], ['luminance', FILTERS_PALETTE_LUM]]) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns, filters: FILTERS_CHANNELS });
  return forms;
}

function chunkBytes(form) {
  return (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);
}

// ---------------------------------------------------------------------------
// PNG row filters.
// ---------------------------------------------------------------------------
function paethPredictor(left, above, upLeft) {
  const p = left + above - upLeft;
  const pa = Math.abs(p - left), pb = Math.abs(p - above), pc = Math.abs(p - upLeft);
  if (pa <= pb && pa <= pc) return left;
  if (pb <= pc) return above;
  return upLeft;
}

function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) { out.set(cur); return; }
  for (let x = 0; x < n; x++) {
    const a = x >= bpp ? cur[x - bpp] : 0;
    const b = prev ? prev[x] : 0;
    const c = (x >= bpp && prev) ? prev[x - bpp] : 0;
    let pred = 0;
    if (type === 1) pred = a;
    else if (type === 2) pred = b;
    else if (type === 3) pred = (a + b) >> 1;
    else pred = paethPredictor(a, b, c);
    out[x] = (cur[x] - pred) & 0xff;
  }
}

function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) { const v = row[i]; s += v < 128 ? v : 256 - v; }
  return s;
}

const BRUTE_CONTEXT = 32768;
const BRUTE_LEVEL = 4;

// The raw data of an image of `samples` (height rows of width x bpp samples),
// each row behind its filter byte, by `choice`: a filter type (0 to 4) for
// every row, or 'minsum', 'pairs' or 'brute'; the lower type on a tie.
function filtered(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = [];
  for (let t = 0; t < 5; t++) { const r = new Uint8Array(stride + 1); r[0] = t; trial.push(r); }
  const seen = new Uint32Array(65536);
  let stamp = 0;
  const pairsOf = (row) => {
    let n = 0;
    stamp++;
    for (let i = 1; i < row.length; i++) {
      const pair = (row[i - 1] << 8) | row[i];
      if (seen[pair] !== stamp) { seen[pair] = stamp; n++; }
    }
    return n;
  };
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0, best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') cost = pairsOf(trial[t].subarray(1));
      else cost = deflateSync(trial[t], before.length === 0 ? { level: BRUTE_LEVEL, memLevel: 9 } : { level: BRUTE_LEVEL, memLevel: 9, dictionary: before }).length;
      if (cost < best) { best = cost; type = t; }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// The screen: each form and filter choice weighed by zlib at level 6, the
// smallest the winner, the first on a tie. Returns the candidates ordered by
// that weight, best first.
function screen(rgba, width, height) {
  const cands = [];
  for (const form of formsOf(rgba)) {
    const extra = chunkBytes(form);
    for (const choice of form.filters) {
      const data = filtered(form.samples, width, height, form.bpp, choice);
      const bytes = deflateSync(data, { level: 6, memLevel: 8 }).length + extra;
      cands.push({ form, choice, data, bytes });
    }
  }
  cands.sort((a, b) => a.bytes - b.bytes);
  return cands;
}

// ---------------------------------------------------------------------------
// DEFLATE: lazy-matching LZ77 + dynamic Huffman, and an optimal-parse pass
// for small (palette) inputs. All deterministic: fixed work budgets, no clock.
// ---------------------------------------------------------------------------
const MAX_MATCH = 258;
const MIN_MATCH = 3;
const WINDOW = 32768;
const HASH_BITS = 15;
const HASH_SIZE = 1 << HASH_BITS;
const HASH_MASK = HASH_SIZE - 1;

const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

function lenSymbol(len) {
  for (let s = 28; s >= 0; s--) if (len >= LEN_BASE[s]) return s;
  return 0;
}
function distSymbol(dist) {
  for (let s = 29; s >= 0; s--) if (dist >= DIST_BASE[s]) return s;
  return 0;
}

// Length-limited Huffman code lengths from frequencies: build an unlimited
// Huffman tree, then fix overflow zlib-style (move leaves down until no
// length exceeds maxLen), then reassign lengths by frequency.
function buildLengths(freq, maxLen) {
  const n = freq.length;
  const lens = new Uint8Array(n);
  const syms = [];
  for (let i = 0; i < n; i++) if (freq[i] > 0) syms.push(i);
  if (syms.length === 0) return lens;
  if (syms.length === 1) { lens[syms[0]] = 1; return lens; }
  const nodes = syms.map((s) => ({ f: freq[s], sym: s, left: null, right: null }));
  nodes.sort((a, b) => a.f - b.f || a.sym - b.sym);
  const q = [];
  let qi = 0, qh = 0;
  const takeMin = () => {
    const a = qi < nodes.length ? nodes[qi] : null;
    const b = qh < q.length ? q[qh] : null;
    if (b === null || (a !== null && a.f <= b.f)) { qi++; return a; }
    qh++; return b;
  };
  while ((nodes.length - qi) + (q.length - qh) > 1) {
    const a = takeMin(), b = takeMin();
    q.push({ f: a.f + b.f, sym: -1, left: a, right: b });
  }
  const root = takeMin();
  const setDepth = (node, d) => {
    if (node.sym >= 0) { lens[node.sym] = d; return; }
    setDepth(node.left, d + 1);
    setDepth(node.right, d + 1);
  };
  setDepth(root, 0);
  const blCount = new Uint32Array(maxLen + 2);
  let overflow = 0;
  for (const s of syms) {
    if (lens[s] > maxLen) overflow++;
    blCount[Math.min(lens[s], maxLen)]++;
  }
  if (overflow > 0) {
    do {
      let m = maxLen - 1;
      while (blCount[m] === 0) m--;
      blCount[m]--;
      blCount[m + 1] += 2;
      blCount[maxLen]--;
      overflow -= 2;
    } while (overflow > 0);
    const byFreq = [...syms].sort((a, b) => freq[b] - freq[a] || a - b);
    let idx = 0;
    for (let len = 1; len <= maxLen; len++) {
      for (let k = 0; k < blCount[len]; k++) lens[byFreq[idx++]] = len;
    }
  }
  return lens;
}

function codesFromLengths(lens) {
  let maxBits = 0;
  for (let i = 0; i < lens.length; i++) if (lens[i] > maxBits) maxBits = lens[i];
  const blCount = new Uint16Array(maxBits + 1);
  for (let i = 0; i < lens.length; i++) blCount[lens[i]]++;
  blCount[0] = 0;
  const nextCode = new Uint16Array(maxBits + 1);
  let code = 0;
  for (let b = 1; b <= maxBits; b++) { code = (code + blCount[b - 1]) << 1; nextCode[b] = code; }
  const codes = new Uint16Array(lens.length);
  for (let i = 0; i < lens.length; i++) if (lens[i]) codes[i] = nextCode[lens[i]]++;
  return { codes, maxBits };
}

class BitWriter {
  constructor() { this.bytes = []; this.acc = 0; this.nbits = 0; }
  write(code, len) {
    this.acc |= code << this.nbits;
    this.nbits += len;
    while (this.nbits >= 8) { this.bytes.push(this.acc & 0xff); this.acc >>>= 8; this.nbits -= 8; }
  }
  writeRev(code, len) {
    for (let i = len - 1; i >= 0; i--) this.write((code >> i) & 1, 1);
  }
  finish() {
    if (this.nbits > 0) this.bytes.push(this.acc & 0xff);
    return new Uint8Array(this.bytes);
  }
}

function seqFreqs(seq) {
  const litFreq = new Uint32Array(286);
  const distFreq = new Uint32Array(30);
  for (const s of seq) {
    if (s.lit !== undefined) litFreq[s.lit]++;
    else { litFreq[257 + lenSymbol(s.len)]++; distFreq[distSymbol(s.dist)]++; }
  }
  litFreq[256]++;
  return { litFreq, distFreq };
}

function seqBitCost(seq, litLens, distLens) {
  let bits = 0;
  for (const s of seq) {
    if (s.lit !== undefined) bits += litLens[s.lit];
    else {
      const ls = lenSymbol(s.len), ds = distSymbol(s.dist);
      bits += litLens[257 + ls] + LEN_EXTRA[ls] + distLens[ds] + DIST_EXTRA[ds];
    }
  }
  bits += litLens[256];
  return bits;
}

// Estimated cost in bits of a dynamic block's header (code-length code plus
// the literal/length and distance code lengths), with hlit/hdist trimmed.
function dynHeaderEstimate(litLens, distLens) {
  let hlit = 286;
  while (hlit > 257 && litLens[hlit - 1] === 0) hlit--;
  let hdist = 30;
  while (hdist > 1 && distLens[hdist - 1] === 0) hdist--;
  const allLens = [...litLens, ...distLens];
  const clFreq = new Uint32Array(19);
  let prevLen = -1, run = 0;
  const flush = () => {
    if (run === 0) return;
    if (prevLen === 0) {
      let r = run;
      while (r >= 11) { const t = Math.min(r, 138); clFreq[18]++; r -= t; }
      if (r >= 3) clFreq[17]++;
      else clFreq[0] += r;
    } else {
      clFreq[prevLen]++;
      let r = run - 1;
      while (r >= 3) { const t = Math.min(r, 6); clFreq[16]++; r -= t; }
      clFreq[prevLen] += r;
    }
    run = 0;
  };
  for (let i = 0; i < hlit + hdist; i++) {
    const v = allLens[i];
    if (v === prevLen) run++;
    else { flush(); prevLen = v; run = 1; }
  }
  flush();
  const clLens = buildLengths(clFreq, 7);
  let bits = 3 + 5 + 5 + 4 + 3 * 19;
  for (let i = 0; i < 19; i++) bits += clFreq[i] * clLens[i];
  return { bits, hlit, hdist, clLens };
}

// Emit one block: dynamic Huffman unless fixed is cheaper.
function emitSeq(bw, seq, litLens, distLens, isLast) {
  const dyn = dynHeaderEstimate(litLens, distLens);
  const dynBits = seqBitCost(seq, litLens, distLens) + dyn.bits;
  const fixedLens = new Uint8Array(288);
  for (let s = 0; s < 288; s++) fixedLens[s] = s < 144 ? 8 : s < 256 ? 9 : s < 280 ? 7 : 8;
  const distLensF = new Uint8Array(30).fill(5);
  const fixBits = seqBitCost(seq, fixedLens, distLensF) + 3;
  if (fixBits <= dynBits) {
    bw.write(isLast ? 1 : 0, 1);
    bw.write(1, 2);
    const { codes: fc } = codesFromLengths(fixedLens);
    const { codes: dc } = codesFromLengths(distLensF);
    for (const s of seq) {
      if (s.lit !== undefined) bw.writeRev(fc[s.lit], fixedLens[s.lit]);
      else {
        const ls = lenSymbol(s.len);
        bw.writeRev(fc[257 + ls], fixedLens[257 + ls]);
        if (LEN_EXTRA[ls]) bw.write(s.len - LEN_BASE[ls], LEN_EXTRA[ls]);
        const ds = distSymbol(s.dist);
        bw.writeRev(dc[ds], 5);
        if (DIST_EXTRA[ds]) bw.write(s.dist - DIST_BASE[ds], DIST_EXTRA[ds]);
      }
    }
    bw.writeRev(fc[256], fixedLens[256]);
    return;
  }
  const { hlit, hdist, clLens } = dyn;
  bw.write(isLast ? 1 : 0, 1);
  bw.write(2, 2);
  bw.write(hlit - 257, 5);
  bw.write(hdist - 1, 5);
  const order = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
  let hclen = 19;
  while (hclen > 4 && clLens[order[hclen - 1]] === 0) hclen--;
  bw.write(hclen - 4, 4);
  for (let i = 0; i < hclen; i++) bw.write(clLens[order[i]], 3);
  const { codes: clCodes } = codesFromLengths(clLens);
  const { codes: litCodes } = codesFromLengths(litLens);
  const { codes: distCodes } = codesFromLengths(distLens);
  const emitLens = (lensArr, count) => {
    let i = 0;
    while (i < count) {
      const v = lensArr[i];
      let run = 1;
      while (i + run < count && lensArr[i + run] === v) run++;
      if (v === 0) {
        let r = run;
        while (r >= 11) { const take = Math.min(r, 138); bw.writeRev(clCodes[18], clLens[18]); bw.write(take - 11, 7); r -= take; }
        if (r >= 3) { bw.writeRev(clCodes[17], clLens[17]); bw.write(r - 3, 3); r = 0; }
        for (let k = 0; k < r; k++) bw.writeRev(clCodes[0], clLens[0]);
      } else {
        bw.writeRev(clCodes[v], clLens[v]);
        let r = run - 1;
        while (r >= 3) { const take = Math.min(r, 6); bw.writeRev(clCodes[16], clLens[16]); bw.write(take - 3, 2); r -= take; }
        for (let k = 0; k < r; k++) bw.writeRev(clCodes[v], clLens[v]);
      }
      i += run;
    }
  };
  emitLens(litLens, hlit);
  emitLens(distLens, hdist);
  for (const s of seq) {
    if (s.lit !== undefined) bw.writeRev(litCodes[s.lit], litLens[s.lit]);
    else {
      const ls = lenSymbol(s.len);
      bw.writeRev(litCodes[257 + ls], litLens[257 + ls]);
      if (LEN_EXTRA[ls]) bw.write(s.len - LEN_BASE[ls], LEN_EXTRA[ls]);
      const ds = distSymbol(s.dist);
      bw.writeRev(distCodes[ds], distLens[ds]);
      if (DIST_EXTRA[ds]) bw.write(s.dist - DIST_BASE[ds], DIST_EXTRA[ds]);
    }
  }
  bw.writeRev(litCodes[256], litLens[256]);
}

// ---------------------------------------------------------------------------
// Lazy-matching LZ77 (hash chains, 32 KiB window, deep chain search).
// ---------------------------------------------------------------------------
function lz77Lazy(data, blockStart, blockEnd, chainLimit) {
  const n = blockEnd - blockStart;
  const head = new Int32Array(HASH_SIZE).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  const seq = [];
  const hashAt = (p) => (((data[p] << 10) ^ (data[p + 1] << 5) ^ data[p + 2]) & HASH_MASK);
  const insertPos = (p) => {
    if (p + 2 >= n) return;
    const h = hashAt(blockStart + p);
    prev[p] = head[h];
    head[h] = p;
  };
  const longestMatch = (p, maxChain) => {
    if (p + MIN_MATCH > n) return { len: 0, dist: 0 };
    const h = hashAt(blockStart + p);
    let cur = head[h];
    let bestLen = 0, bestDist = 0;
    let chain = 0;
    const limit = p > WINDOW ? p - WINDOW : 0;
    const maxL = Math.min(MAX_MATCH, n - p);
    const base = blockStart + p;
    while (cur >= limit && cur >= 0 && chain < maxChain) {
      chain++;
      const cp = blockStart + cur;
      if (data[cp + bestLen] === data[base + bestLen]) {
        let len = 0;
        while (len < maxL && data[cp + len] === data[base + len]) len++;
        if (len > bestLen) {
          bestLen = len; bestDist = p - cur;
          if (len >= maxL) break;
        }
      }
      cur = prev[cur];
    }
    return { len: bestLen, dist: bestDist };
  };
  let pos = 0;
  while (pos < n) {
    const m = longestMatch(pos, chainLimit);
    if (m.len >= MIN_MATCH) {
      const m2 = longestMatch(pos + 1, chainLimit);
      if (m2.len > m.len) {
        seq.push({ lit: data[blockStart + pos] });
        insertPos(pos);
        pos++;
        continue;
      }
      seq.push({ len: m.len, dist: m.dist });
      for (let k = 0; k < m.len; k++) insertPos(pos + k);
      pos += m.len;
    } else {
      seq.push({ lit: data[blockStart + pos] });
      insertPos(pos);
      pos++;
    }
  }
  return seq;
}

// Lazy deflate: one pass, dynamic Huffman per block.
function deflateLazy(data, chainLimit, blockSize) {
  const bw = new BitWriter();
  for (let start = 0; start < data.length; start += blockSize) {
    const end = Math.min(data.length, start + blockSize);
    const seq = lz77Lazy(data, start, end, chainLimit);
    const f = seqFreqs(seq);
    emitSeq(bw, seq, buildLengths(f.litFreq, 15), buildLengths(f.distFreq, 15), end >= data.length);
  }
  return bw.finish();
}

// ---------------------------------------------------------------------------
// Optimal-parse deflate for small inputs: precompute, per position, the
// Pareto frontier of (length, distance) pairs (strictly increasing length,
// each at the smallest distance achieving it), then a shortest-path parse
// over the block with the current Huffman costs, iterated a few times.
// ---------------------------------------------------------------------------
const MAXC = 6;

function precomputeMatches(data, start, end, chainLimit) {
  const n = end - start;
  const candCount = new Uint8Array(n);
  const candPairs = new Int32Array(n * MAXC);
  const head = new Int32Array(HASH_SIZE).fill(-1);
  const prev = new Int32Array(n).fill(-1);
  const hashAt = (p) => (((data[p] << 10) ^ (data[p + 1] << 5) ^ data[p + 2]) & HASH_MASK);
  let prevLen = 0, prevDist = 0;
  for (let p = 0; p < n; p++) {
    let cnt = 0;
    let bestLen = 0;
    const addPair = (len, dist) => {
      if (len < MIN_MATCH || len <= bestLen) return;
      if (cnt < MAXC) candPairs[p * MAXC + cnt] = len | (dist << 16);
      cnt++;
      bestLen = len;
    };
    if (prevLen >= 4 && p > 0) {
      const d = prevDist;
      let len = 0;
      const maxL = Math.min(MAX_MATCH, n - p);
      const base = start + p, cp = start + p - d;
      while (len < maxL && data[cp + len] === data[base + len]) len++;
      addPair(len, d);
    }
    if (bestLen < MAX_MATCH && p + MIN_MATCH <= n) {
      const h = hashAt(start + p);
      let cur = head[h];
      let chain = 0;
      const limit = p > WINDOW ? p - WINDOW : 0;
      const maxL = Math.min(MAX_MATCH, n - p);
      const base = start + p;
      while (cur >= limit && cur >= 0 && chain < chainLimit) {
        chain++;
        const cp = start + cur;
        if (bestLen === 0 || data[cp + bestLen] === data[base + bestLen]) {
          let len = 0;
          while (len < maxL && data[cp + len] === data[base + len]) len++;
          addPair(len, p - cur);
          if (len >= maxL) break;
        }
        cur = prev[cur];
      }
    }
    candCount[p] = Math.min(cnt, MAXC);
    if (p + 2 < n) {
      const h = hashAt(start + p);
      prev[p] = head[h];
      head[h] = p;
    }
    prevLen = bestLen;
    prevDist = cnt > 0 ? (candPairs[p * MAXC] >> 16) : 0;
  }
  return { candCount, candPairs };
}

const LEN_BREAKS = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];

function optimalParse(data, start, end, candCount, candPairs, litLens, distLens) {
  const n = end - start;
  const lenCost = new Float64Array(259);
  for (let l = 3; l <= 258; l++) { const s = lenSymbol(l); lenCost[l] = litLens[257 + s] + LEN_EXTRA[s]; }
  const distCost = new Float64Array(WINDOW + 1);
  for (let d = 1; d <= WINDOW; d++) { const s = distSymbol(d); distCost[d] = distLens[s] + DIST_EXTRA[s]; }
  const INF = Infinity;
  const cost = new Float64Array(n + 1).fill(INF);
  const prevPos = new Int32Array(n + 1);
  const choiceLen = new Int16Array(n + 1);
  const choiceDist = new Int32Array(n + 1);
  cost[0] = 0;
  for (let i = 0; i < n; i++) {
    const c = cost[i];
    if (c === INF) continue;
    const lc = c + litLens[data[start + i]];
    if (lc < cost[i + 1]) { cost[i + 1] = lc; prevPos[i + 1] = i; choiceLen[i + 1] = 0; }
    const cnt = candCount[i];
    if (cnt === 0) continue;
    let prevLen = 2;
    for (let k = 0; k < cnt; k++) {
      const pair = candPairs[i * MAXC + k];
      const len = pair & 0xffff;
      const dist = pair >>> 16;
      const dc = distCost[dist];
      for (let b = 0; b < LEN_BREAKS.length; b++) {
        const l = LEN_BREAKS[b];
        if (l <= prevLen) continue;
        if (l > len) break;
        const nc = c + lenCost[l] + dc;
        if (nc < cost[i + l]) { cost[i + l] = nc; prevPos[i + l] = i; choiceLen[i + l] = l; choiceDist[i + l] = dist; }
      }
      if (len > prevLen && LEN_BREAKS.indexOf(len) === -1) {
        const nc = c + lenCost[len] + dc;
        if (nc < cost[i + len]) { cost[i + len] = nc; prevPos[i + len] = i; choiceLen[i + len] = len; choiceDist[i + len] = dist; }
      }
      prevLen = len;
    }
  }
  const seq = [];
  let p = n;
  while (p > 0) {
    const prev = prevPos[p];
    const l = choiceLen[p];
    if (l === 0) seq.push({ lit: data[start + prev] });
    else seq.push({ len: l, dist: choiceDist[p] });
    p = prev;
  }
  seq.reverse();
  return seq;
}

function deflateOptimal(data, chainLimit, blockSize, iterations) {
  const bw = new BitWriter();
  const fixedLens = new Uint8Array(288);
  for (let s = 0; s < 288; s++) fixedLens[s] = s < 144 ? 8 : s < 256 ? 9 : s < 280 ? 7 : 8;
  const fixedDistLens = new Uint8Array(30).fill(5);
  for (let start = 0; start < data.length; start += blockSize) {
    const end = Math.min(data.length, start + blockSize);
    const { candCount, candPairs } = precomputeMatches(data, start, end, chainLimit);
    let litLens = fixedLens, distLens = fixedDistLens;
    let seq = null;
    for (let it = 0; it < iterations; it++) {
      seq = optimalParse(data, start, end, candCount, candPairs, litLens, distLens);
      const f = seqFreqs(seq);
      litLens = buildLengths(f.litFreq, 15);
      distLens = buildLengths(f.distFreq, 15);
    }
    emitSeq(bw, seq, litLens, distLens, end >= data.length);
  }
  return bw.finish();
}

// ---------------------------------------------------------------------------
// zlib wrapper and the PNG of one form.
// ---------------------------------------------------------------------------
function zlibWrap(rawDeflate, original) {
  const out = new Uint8Array(2 + rawDeflate.length + 4);
  out[0] = 0x78; out[1] = 0xda;
  out.set(rawDeflate, 2);
  const a = adler32(original);
  out[2 + rawDeflate.length] = (a >>> 24) & 0xff;
  out[3 + rawDeflate.length] = (a >>> 16) & 0xff;
  out[4 + rawDeflate.length] = (a >>> 8) & 0xff;
  out[5 + rawDeflate.length] = a & 0xff;
  return out;
}

function pngOfForm(width, height, form, idat) {
  const chunks = [['IHDR', ihdrOf(width, height, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

// ---------------------------------------------------------------------------
// One image: screen the forms, deflate the best candidates, write the
// smallest exact PNG. Palette images also try the optimal-parse deflate.
// ---------------------------------------------------------------------------
const LAZY_CHAIN = 4096;
const LAZY_BLOCK = 1000000;
const OPT_CHAIN = 1024;
const OPT_BLOCK = 1000000;
const OPT_ITER = 2;
const OPT_MAX_DATA = 1000000;

function squeezeOne(rgba, width, height) {
  const cands = screen(rgba, width, height);
  // Re-weigh the best two distinct candidates with the entry's own deflate.
  const tried = [];
  for (const cand of cands) {
    if (tried.length >= 2) break;
    if (tried.some((t) => t.form === cand.form && t.choice === cand.choice)) continue;
    tried.push(cand);
  }
  let best = null;
  let bestPalette = null;
  for (const cand of tried) {
    const raw = deflateLazy(cand.data, LAZY_CHAIN, LAZY_BLOCK);
    const png = pngOfForm(width, height, cand.form, zlibWrap(raw, cand.data));
    if (best === null || png.length < best.png.length) best = { png, cand, raw };
    if (cand.form.colourType === 3 && (bestPalette === null || raw.length < bestPalette.raw.length)) {
      bestPalette = { cand, raw };
    }
  }
  // Palette images also try the optimal-parse deflate, once, on the palette
  // candidate with the smallest lazy stream: the optimal parse can flip the
  // ranking (a palette whose lazy stream looks worse can win after it), and
  // running it on every candidate would blow the wall budget.
  if (bestPalette !== null && bestPalette.cand.data.length <= OPT_MAX_DATA) {
    const opt = deflateOptimal(bestPalette.cand.data, OPT_CHAIN, OPT_BLOCK, OPT_ITER);
    if (opt.length < bestPalette.raw.length) {
      const png = pngOfForm(width, height, bestPalette.cand.form, zlibWrap(opt, bestPalette.cand.data));
      if (png.length < best.png.length) best = { png, cand: bestPalette.cand, raw: opt };
    }
  }
  return best.png;
}

// ---------------------------------------------------------------------------
// Main: every instance under /input/<id>/image.png -> /output/<id>/image.png.
// ---------------------------------------------------------------------------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const image = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  if (!image.ok) throw new Error(`${id}/image.png: ${image.why}`);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), squeezeOne(image.rgba, image.width, image.height));
}
