// png-squeeze-01 entry: squeeze 1280x720 RGBA screenshots losslessly.
// Strategy: pick the smallest exact form (palette / grey / grey+alpha / RGB / RGBA,
// with a tRNS key when a single fully-transparent colour exists), screen per-row
// filter choices (fixed, min-sum, fewest-pairs, deflate-scored brute force) at
// zlib level 6, then write the winner at zlib level 9 (best of two strategies).
// Node 22 stdlib only, no clock reads, no network, fully deterministic.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { constants, deflateSync, inflateSync } from 'node:zlib';

const SIGNATURE = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const CHANNELS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 } as const;

const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();

function crc32(bytes: Uint8Array, start = 0, end = bytes.length): number {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

const ascii = (s: string) => Uint8Array.from(s, (ch) => ch.charCodeAt(0));

function pngOf(chunks: [string, Uint8Array][]): Uint8Array {
  let size = SIGNATURE.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIGNATURE, 0);
  let at = SIGNATURE.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out.set(ascii(type), at + 4);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

function ihdrOf(width: number, height: number, colourType: number): Uint8Array {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

function paeth(a: number, b: number, c: number): number {
  const p = a + b - c;
  const pa = Math.abs(p - a);
  const pb = Math.abs(p - b);
  const pc = Math.abs(p - c);
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

/** Decode a PNG into RGBA (4 bytes/pixel, rows top to bottom). Handles types 0,2,3,4,6. */
function decodePng(bytes: Uint8Array): { width: number; height: number; rgba: Uint8Array } {
  if (bytes.length < 8 || SIGNATURE.some((b, i) => bytes[i] !== b)) throw new Error('not a PNG');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let header: { width: number; height: number; colourType: number } | null = null;
  let palette: Uint8Array | null = null;
  let trns: Uint8Array | null = null;
  const idat: Uint8Array[] = [];
  let ended = false;
  while (at < bytes.length) {
    if (ended) throw new Error('bytes after IEND');
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { width: dv.getUint32(0), height: dv.getUint32(4), colourType: data[9] };
      if (data[8] !== 8 || data[12] !== 0) throw new Error('unsupported bit depth/interlace');
    } else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') ended = true;
  }
  if (!header || !ended || idat.length === 0) throw new Error('incomplete PNG');
  const { width, height, colourType } = header;
  const bpp = (CHANNELS as Record<number, number>)[colourType];
  const stride = width * bpp;
  const expected = height * (stride + 1);
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat), { maxOutputLength: expected + 1 });
  if (raw.length !== expected) throw new Error('bad inflate length');
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
    } else if (ft === 4) {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
        samples[o + i] = raw[src + i] + paeth(a, b, c);
      }
    } else throw new Error('bad filter type');
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s];
      rgba[d + 1] = samples[s + 1];
      rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    if (palette === null) throw new Error('palette PNG without PLTE');
    const entries = palette.length / 3;
    const lut = new Uint8Array(entries * 4);
    for (let e = 0; e < entries; e++) {
      lut[e * 4] = palette[e * 3];
      lut[e * 4 + 1] = palette[e * 3 + 1];
      lut[e * 4 + 2] = palette[e * 3 + 2];
      lut[e * 4 + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      if (e >= entries) throw new Error('palette index out of range');
      rgba[d] = lut[e * 4];
      rgba[d + 1] = lut[e * 4 + 1];
      rgba[d + 2] = lut[e * 4 + 2];
      rgba[d + 3] = lut[e * 4 + 3];
    }
  }
  return { width, height, rgba };
}

/** Image analysis: opaque? grey? colours when at most 256 distinct RGBA values. */
function analyse(rgba: Uint8Array): {
  opaque: boolean;
  grey: boolean;
  colours: { rgba: number[]; word: number; count: number }[] | null;
} {
  const n = rgba.length >>> 2;
  const u32 = new Uint32Array(rgba.buffer, rgba.byteOffset, n);
  let opaque = true;
  let grey = true;
  const counts = new Map<number, number>();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  const colours = many
    ? null
    : [...counts.keys()].map((c) => {
        const b = new Uint8Array(Uint32Array.of(c).buffer);
        return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c)! };
      });
  return { opaque, grey, colours };
}

/** The one fully-transparent value the image may key by tRNS, or null. */
function transparentKey(rgba: Uint8Array, grey: boolean): number | null {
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

function samplesOf(rgba: Uint8Array, ct: number): Uint8Array {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    } else {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}

type Colour = { rgba: number[]; word: number; count: number };

function paletteOrder(colours: Colour[], order: string): Colour[] {
  const lum = (c: Colour) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  return [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
}

function paletteForm(
  rgba: Uint8Array,
  colours: Colour[],
  order: string,
): { plte: Uint8Array; trns: Uint8Array | null; indices: Uint8Array } {
  const entries = paletteOrder(colours, order);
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
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i])!;
  return { plte, trns, indices };
}

interface Form {
  colourType: number;
  bpp: number;
  samples: Uint8Array;
  plte: Uint8Array | null;
  trns: Uint8Array | null;
  filters: (number | string)[];
}

/** The exact forms an image can be written in, with the filter choices each is screened with. */
function formsOf(rgba: Uint8Array): Form[] {
  const { opaque, grey, colours } = analyse(rgba);
  const forms: Form[] = [];
  if (colours !== null) {
    for (const [order, filters] of [
      ['count', [0]],
      ['luminance', [0, 'minsum', 'brute']],
    ] as const) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct: number;
  let trns: Uint8Array | null = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct]!;
  forms.push({
    colourType: ct,
    bpp,
    samples: samplesOf(rgba, ct),
    plte: null,
    trns,
    filters: [0, 1, 2, 4, 'minsum', 'pairs', 'brute'],
  });
  return forms;
}

/** Filter one row of `cur` (bpp a pixel, `prev` the row above or null) by `type` into out. */
function filterRow(type: number, cur: Uint8Array, prev: Uint8Array | null, bpp: number, out: Uint8Array): void {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}

/** Sum of a filtered row's bytes read as signed (-128..127), absolute. */
function signedSum(row: Uint8Array): number {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

/** Fewest-distinct-pairs cost of a filtered row. */
function pairsOf(row: Uint8Array, seen: Uint32Array, stamp: number): number {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) {
      seen[pair] = stamp;
      n++;
    }
  }
  return n;
}

const BRUTE_CONTEXT = 32768;
const BRUTE_LEVEL = 6;
const SCREEN = { level: 6, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY } as const;

/**
 * The raw filtered data of an image of `samples`, each row behind its filter byte,
 * by `choice`: a fixed type, or 'minsum', 'pairs', 'brute' (each row the filter whose
 * trial compresses smallest by zlib at level 4 after the 32 KiB written before it).
 */
function filtered(
  samples: Uint8Array,
  width: number,
  height: number,
  bpp: number,
  choice: number | string,
  raw: Uint8Array,
): Uint8Array {
  const stride = width * bpp;
  const trial = Array.from({ length: 5 }, (_, t) => {
    const row = new Uint8Array(stride + 1);
    row[0] = t;
    return row;
  });
  const seen = new Uint32Array(65536);
  let stamp = 0;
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
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost: number;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
      else
        cost = deflateSync(
          trial[t],
          before.length === 0
            ? { level: BRUTE_LEVEL, memLevel: 9 }
            : { level: BRUTE_LEVEL, memLevel: 9, dictionary: before },
        ).length;
      if (cost < best) {
        best = cost;
        type = t;
      }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

const chunkBytes = (form: Form) =>
  (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);

/** Screen every form and filter choice at zlib level 6; return the smallest. */
function screen(rgba: Uint8Array, width: number, height: number): { form: Form; data: Uint8Array; bytes: number } {
  let best: { form: Form; data: Uint8Array; bytes: number } | null = null;
  let spare: Uint8Array | null = null;
  for (const form of formsOf(rgba)) {
    const size = height * (width * form.bpp + 1);
    const chunks = chunkBytes(form);
    for (const choice of form.filters) {
      const data = filtered(
        form.samples,
        width,
        height,
        form.bpp,
        choice,
        spare !== null && spare.length === size ? spare : new Uint8Array(size),
      );
      spare = null;
      const zlib = deflateSync(data, SCREEN);
      const bytes = zlib.length + chunks;
      if (best === null || bytes < best.bytes) {
        if (best !== null) spare = best.data;
        best = { form, data, bytes };
      } else spare = data;
    }
  }
  return best!;
}

function pngOfForm(width: number, height: number, form: Form, idat: Uint8Array): Uint8Array {
  const chunks: [string, Uint8Array][] = [['IHDR', ihdrOf(width, height, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

/** Compress one image: screen at level 6, write the winner at level 9 or with the
 *  custom deflate, whichever is smaller (the custom stream is only kept when it
 *  inflates back to exactly the filtered data). */
function squeeze(rgba: Uint8Array, width: number, height: number): Uint8Array {
  const { form, data } = screen(rgba, width, height);
  let best: Uint8Array | null = null;
  for (const strategy of [constants.Z_DEFAULT_STRATEGY, constants.Z_FILTERED]) {
    const zlib = deflateSync(data, { level: 9, memLevel: 9, strategy });
    if (best === null || zlib.length < best.length) best = zlib;
  }
  const custom = deflateOptimal(data);
  if (custom.length < best.length) {
    try {
      const back = inflateSync(custom, { maxOutputLength: data.length + 1 });
      if (back.length === data.length && Buffer.compare(back, data) === 0) best = custom;
    } catch {
      // Keep zlib's stream.
    }
  }
  return pngOfForm(width, height, form, new Uint8Array(best!.buffer, best!.byteOffset, best!.length));
}


// ---- Custom DEFLATE (zopfli-style): lazy matching with a Huffman cost model,
// per-block dynamic/fixed Huffman choice, length-limited Huffman via package-merge. ----

const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];

function lenSymbol(len: number): number {
  for (let s = 28; s >= 0; s--) if (len >= LEN_BASE[s]) return s;
  return 0;
}
function distSymbol(d: number): number {
  for (let s = 29; s >= 0; s--) if (d >= DIST_BASE[s]) return s;
  return 0;
}

function adler32(bytes: Uint8Array): number {
  let a = 1;
  let b = 0;
  for (let i = 0; i < bytes.length; ) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) {
      a += bytes[i];
      b += a;
    }
    a %= 65521;
    b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

/** LSB-first bit writer over a growing byte array. */
class BitWriter {
  bytes: number[] = [];
  bitBuf = 0;
  bitCnt = 0;
  writeBits(value: number, len: number): void {
    this.bitBuf |= value << this.bitCnt;
    this.bitCnt += len;
    while (this.bitCnt >= 8) {
      this.bytes.push(this.bitBuf & 0xff);
      this.bitBuf >>>= 8;
      this.bitCnt -= 8;
    }
  }
  /** Write a Huffman code (its bits reversed, MSB first on the wire). */
  writeCode(code: number, len: number): void {
    let rev = 0;
    for (let i = 0; i < len; i++) rev = (rev << 1) | ((code >>> i) & 1);
    this.writeBits(rev, len);
  }
  align(): void {
    if (this.bitCnt > 0) {
      this.bytes.push(this.bitBuf & 0xff);
      this.bitBuf = 0;
      this.bitCnt = 0;
    }
  }
  bitLength(): number {
    return this.bytes.length * 8 + this.bitCnt;
  }
  finish(): Uint8Array {
    this.align();
    return Uint8Array.from(this.bytes);
  }
}

/**
 * Length-limited Huffman code lengths (max `maxLen`) for `freqs`, by the
 * package-merge algorithm: a symbol's length is how many of the final list's
 * packages contain it. Returns all zeros when nothing is used.
 */
function lengthLimitedLengths(freqs: ArrayLike<number>, maxLen: number): Uint8Array {
  const n = freqs.length;
  const out = new Uint8Array(n);
  const syms: number[] = [];
  for (let i = 0; i < n; i++) if (freqs[i] > 0) syms.push(i);
  if (syms.length === 0) return out;
  if (syms.length === 1) {
    out[syms[0]] = 1;
    return out;
  }
  const sorted = syms.slice().sort((a, b) => freqs[a] - freqs[b] || a - b);
  const limit = 2 * syms.length - 2;
  let list = sorted.map((s) => ({ w: freqs[s], m: [s] }));
  for (let level = 1; level < maxLen; level++) {
    const packaged: { w: number; m: number[] }[] = [];
    for (let i = 0; i + 1 < list.length; i += 2) {
      packaged.push({ w: list[i].w + list[i + 1].w, m: list[i].m.concat(list[i + 1].m) });
    }
    const merged: { w: number; m: number[] }[] = [];
    let a = 0;
    let b = 0;
    while (merged.length < limit && (a < packaged.length || b < sorted.length)) {
      if (b >= sorted.length || (a < packaged.length && packaged[a].w <= freqs[sorted[b]])) merged.push(packaged[a++]);
      else merged.push({ w: freqs[sorted[b]], m: [sorted[b]] }), b++;
    }
    list = merged;
  }
  for (const item of list) for (const s of item.m) out[s]++;
  return out;
}

/** Canonical Huffman codes for `lengths`: codes[i] is the code of symbol i. */
function canonicalCodes(lengths: Uint8Array): Uint32Array {
  let maxLen = 0;
  for (const l of lengths) if (l > maxLen) maxLen = l;
  const blCount = new Uint32Array(maxLen + 1);
  for (const l of lengths) if (l) blCount[l]++;
  const nextCode = new Uint32Array(maxLen + 2);
  let code = 0;
  for (let bits = 1; bits <= maxLen; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    nextCode[bits] = code;
  }
  const codes = new Uint32Array(lengths.length);
  for (let i = 0; i < lengths.length; i++) {
    const l = lengths[i];
    if (l) codes[i] = nextCode[l]++;
  }
  return codes;
}


// Token stream: literal b is the token b (0..255); a match is 256 + (len-3)*32768 + (dist-1).
const MAX_CHAIN = 16384;
const LAZY_LIMIT = 258;
const HASH_BITS = 15;
const HASH_SIZE = 1 << HASH_BITS;
const HASH_MASK = HASH_SIZE - 1;

function hash3(d: Uint8Array, p: number): number {
  return ((((d[p] << 16) ^ (d[p + 1] << 8) ^ d[p + 2]) * 0x9e3779b1) >>> (32 - HASH_BITS)) & HASH_MASK;
}

/**
 * Tokenize data[start, end) with lazy matching (zlib-style): a match is taken
 * unless the match one byte later is strictly longer. The window reaches
 * 32 KiB before `start`. Returns the token array.
 */
function tokenize(data: Uint8Array, start: number, end: number): Int32Array {
  const winStart = Math.max(0, start - 32768);
  const head = new Int32Array(HASH_SIZE).fill(-1);
  const prev = new Int32Array(end - winStart).fill(-1);
  const insert = (p: number) => {
    if (p + 2 >= end) return;
    const h = hash3(data, p);
    prev[p - winStart] = head[h];
    head[h] = p;
  };
  for (let p = winStart; p < start; p++) insert(p);

  const findMatch = (pos: number): { len: number; dist: number } => {
    const maxLen = Math.min(258, end - pos);
    if (maxLen < 3) return { len: 0, dist: 0 };
    const h = hash3(data, pos);
    let cand = head[h];
    let bestLen = 2;
    let bestDist = 0;
    let chain = 0;
    while (cand >= 0 && chain < MAX_CHAIN) {
      const d = pos - cand;
      if (d > 32768) break;
      if (data[cand + bestLen] === data[pos + bestLen] && data[cand] === data[pos]) {
        let l = 0;
        while (l < maxLen && data[cand + l] === data[pos + l]) l++;
        if (l > bestLen) {
          bestLen = l;
          bestDist = d;
          if (l >= maxLen) break;
        }
      }
      cand = prev[cand - winStart];
      chain++;
    }
    return bestLen >= 3 ? { len: bestLen, dist: bestDist } : { len: 0, dist: 0 };
  };

  const toks: number[] = [];
  let pos = start;
  while (pos < end) {
    const m = findMatch(pos);
    if (m.len >= 3 && m.len < LAZY_LIMIT) {
      // Lazy step: take the match unless the one a byte later is longer.
      insert(pos);
      const m2 = findMatch(pos + 1);
      if (m2.len > m.len) {
        toks.push(data[pos]);
        pos++;
        continue;
      }
    }
    if (m.len >= 3) {
      toks.push(256 + (m.len - 3) * 32768 + (m.dist - 1));
      for (let q = pos + (m.len < LAZY_LIMIT ? 1 : 0); q < pos + m.len; q++) insert(q);
      pos += m.len;
    } else {
      toks.push(data[pos]);
      insert(pos);
      pos++;
    }
  }
  return Int32Array.from(toks);
}

/** Frequencies of literals/lengths (288) and distances (32) over a token array. */
function tokenFreqs(toks: Int32Array): { litFreq: Uint32Array; distFreq: Uint32Array } {
  const litFreq = new Uint32Array(288);
  const distFreq = new Uint32Array(32);
  for (const t of toks) {
    if (t < 256) litFreq[t]++;
    else {
      const v = t - 256;
      const len = (v / 32768 | 0) + 3;
      const dist = (v % 32768) + 1;
      litFreq[257 + lenSymbol(len)]++;
      distFreq[distSymbol(dist)]++;
    }
  }
  litFreq[256]++; // end of block
  return { litFreq, distFreq };
}

/** Bit cost of a token array under code lengths litLen/distLen (data bits only, no header). */
function tokenBits(toks: Int32Array, litLen: Uint8Array, distLen: Uint8Array): number {
  let bits = litLen[256]; // end of block
  for (const t of toks) {
    if (t < 256) bits += litLen[t];
    else {
      const v = t - 256;
      const len = (v / 32768 | 0) + 3;
      const dist = (v % 32768) + 1;
      const ls = lenSymbol(len);
      const ds = distSymbol(dist);
      bits += litLen[257 + ls] + LEN_EXTRA[ls] + distLen[ds] + DIST_EXTRA[ds];
    }
  }
  return bits;
}

const FIXED_LIT_LEN = (() => {
  const l = new Uint8Array(288);
  for (let i = 0; i < 144; i++) l[i] = 8;
  for (let i = 144; i < 256; i++) l[i] = 9;
  for (let i = 256; i < 280; i++) l[i] = 7;
  for (let i = 280; i < 288; i++) l[i] = 8;
  return l;
})();
const FIXED_DIST_LEN = new Uint8Array(32).fill(5);


const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
const FIXED_LIT_CODES = canonicalCodes(FIXED_LIT_LEN);
const FIXED_DIST_CODES = canonicalCodes(FIXED_DIST_LEN);

/** RLE of a code-length sequence for the dynamic header (symbols 16/17/18). */
function rleLengths(lengths: Uint8Array): { syms: number[]; extras: number[]; freq: Uint32Array } {
  const syms: number[] = [];
  const extras: number[] = [];
  const freq = new Uint32Array(19);
  let i = 0;
  const n = lengths.length;
  while (i < n) {
    const v = lengths[i];
    let run = 1;
    while (i + run < n && lengths[i + run] === v) run++;
    if (v === 0) {
      let r = run;
      while (r >= 11) {
        const take = Math.min(r, 138);
        syms.push(18);
        extras.push(take - 11);
        freq[18]++;
        r -= take;
      }
      if (r >= 3) {
        syms.push(17);
        extras.push(r - 3);
        freq[17]++;
        r = 0;
      }
      while (r > 0) {
        syms.push(0);
        extras.push(0);
        freq[0]++;
        r--;
      }
    } else {
      syms.push(v);
      extras.push(0);
      freq[v]++;
      let r = run - 1;
      while (r >= 3) {
        const take = Math.min(r, 6);
        syms.push(16);
        extras.push(take - 3);
        freq[16]++;
        r -= take;
      }
      while (r > 0) {
        syms.push(v);
        extras.push(0);
        freq[v]++;
        r--;
      }
    }
    i += run;
  }
  return { syms, extras, freq };
}

/** Write one deflate block for data[start, end): dynamic, fixed or stored, whichever is smallest. */
function encodeBlock(w: BitWriter, data: Uint8Array, start: number, end: number, isLast: boolean): void {
  const toks = tokenize(data, start, end);
  const f1 = tokenFreqs(toks);
  const litLen = lengthLimitedLengths(f1.litFreq, 15);
  const distLen = lengthLimitedLengths(f1.distFreq, 15);
  const bestBits = tokenBits(toks, litLen, distLen);
  // A block with no matches still needs one distance code (length 1) in the header.
  let hasMatch = false;
  for (const t of toks) if (t >= 256) {
    hasMatch = true;
    break;
  }
  if (!hasMatch) distLen[0] = 1;

  let hlit = 257;
  for (let i = 286; i >= 257; i--) if (litLen[i] > 0) {
    hlit = i + 1;
    break;
  }
  let hdist = 1;
  for (let i = 31; i >= 0; i--) if (distLen[i] > 0) {
    hdist = i + 1;
    break;
  }
  const seq = new Uint8Array(hlit + hdist);
  seq.set(litLen.subarray(0, hlit), 0);
  seq.set(distLen.subarray(0, hdist), hlit);
  const rle = rleLengths(seq);
  const clLen = lengthLimitedLengths(rle.freq, 7);
  // The code-length code needs at least two codes (a single one is not a complete code).
  let clNonZero = 0;
  for (const l of clLen) if (l > 0) clNonZero++;
  if (clNonZero === 1) {
    for (const s of CL_ORDER) {
      if (clLen[s] === 0) {
        clLen[s] = 1;
        break;
      }
    }
  }
  let hclen = 4;
  for (let i = 18; i >= 4; i--) if (clLen[CL_ORDER[i]] > 0) {
    hclen = i + 1;
    break;
  }
  const clCodes = canonicalCodes(clLen);
  let headerBits = 3 + 5 + 5 + 4 + hclen * 3;
  for (let i = 0; i < rle.syms.length; i++) {
    const s = rle.syms[i];
    headerBits += clLen[s] + (s === 16 ? 2 : s === 17 ? 3 : s === 18 ? 7 : 0);
  }
  const dynamicBits = headerBits + bestBits;
  const fixedBits = 3 + tokenBits(toks, FIXED_LIT_LEN, FIXED_DIST_LEN);
  const pad = (8 - ((w.bitLength() + 3) % 8)) % 8;
  const storedBits = 3 + pad + 32 + (end - start) * 8;

  const litCodes = canonicalCodes(litLen);
  const distCodes = canonicalCodes(distLen);
  const writeTokens = (lc: Uint32Array, ll: Uint8Array, dc: Uint32Array, dl: Uint8Array) => {
    for (const t of toks) {
      if (t < 256) w.writeCode(lc[t], ll[t]);
      else {
        const v = t - 256;
        const len = ((v / 32768) | 0) + 3;
        const dist = (v % 32768) + 1;
        const ls = lenSymbol(len);
        const ds = distSymbol(dist);
        w.writeCode(lc[257 + ls], ll[257 + ls]);
        if (LEN_EXTRA[ls]) w.writeBits(len - LEN_BASE[ls], LEN_EXTRA[ls]);
        w.writeCode(dc[ds], dl[ds]);
        if (DIST_EXTRA[ds]) w.writeBits(dist - DIST_BASE[ds], DIST_EXTRA[ds]);
      }
    }
    w.writeCode(lc[256], ll[256]);
  };

  if (storedBits <= dynamicBits && storedBits <= fixedBits && end - start <= 65535) {
    w.writeBits(isLast ? 1 : 0, 1);
    w.writeBits(0, 2);
    w.align();
    const len = end - start;
    w.bytes.push(len & 0xff, len >>> 8, ~len & 0xff, (~len >>> 8) & 0xff);
    for (let i = start; i < end; i++) w.bytes.push(data[i]);
  } else if (fixedBits <= dynamicBits) {
    w.writeBits(isLast ? 1 : 0, 1);
    w.writeBits(1, 2);
    writeTokens(FIXED_LIT_CODES, FIXED_LIT_LEN, FIXED_DIST_CODES, FIXED_DIST_LEN);
  } else {
    w.writeBits(isLast ? 1 : 0, 1);
    w.writeBits(2, 2);
    w.writeBits(hlit - 257, 5);
    w.writeBits(hdist - 1, 5);
    w.writeBits(hclen - 4, 4);
    for (let i = 0; i < hclen; i++) w.writeBits(clLen[CL_ORDER[i]], 3);
    for (let i = 0; i < rle.syms.length; i++) {
      const s = rle.syms[i];
      w.writeCode(clCodes[s], clLen[s]);
      if (s === 16) w.writeBits(rle.extras[i], 2);
      else if (s === 17) w.writeBits(rle.extras[i], 3);
      else if (s === 18) w.writeBits(rle.extras[i], 7);
    }
    writeTokens(litCodes, litLen, distCodes, distLen);
  }
}

const BLOCK_BYTES = 200000;

/** A whole zlib stream of `data`, written by the custom optimal-ish deflate. */
function deflateOptimal(data: Uint8Array): Uint8Array {
  const w = new BitWriter();
  let start = 0;
  while (start < data.length) {
    const end = Math.min(data.length, start + BLOCK_BYTES);
    encodeBlock(w, data, start, end, end === data.length);
    start = end;
  }
  const body = w.finish();
  const out = new Uint8Array(2 + body.length + 4);
  out[0] = 0x78;
  out[1] = 0xda;
  out.set(body, 2);
  new DataView(out.buffer).setUint32(2 + body.length, adler32(data));
  return out;
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const image = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), squeeze(image.rgba, image.width, image.height));
}
