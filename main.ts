// Fastest Top-10 Word Frequency Sprint in Node (make.fun b36d0636).
// Reads the only file in /input (<id>.in), writes /output/<id>.out:
// the 10 most frequent lowercase a-z words, '<word> <count>' per line,
// count descending, then word lexicographically ascending.
//
// Counting is a single byte scan with three tiers, so the hot path never
// allocates a string or hashes text:
//   len 1-4   : direct Int32Array counters indexed by the base-26 word code
//   len 5-12  : open-addressing table (typed arrays) keyed by the exact
//               (hi, lo, len) base-26 code pair — collisions impossible
//   len 13+   : open-addressing table keyed by a sampled hash, every hit
//               verified byte-exactly against the stored slice; long tails
//               are skipped with windowed native memchr
// A base-27 lexkey (digits+1, zero-padded to 10) is accumulated during the
// scan, so lexicographic order is a single numeric compare (full compare
// only on a lexkey tie). Top-10 selection finds the threshold count with a
// histogram, then keeps the smallest few tied words by lexkey — only
// finalists are ever turned into strings.
import { readFileSync, writeFileSync, readdirSync } from 'node:fs';

const POW27 = [1, 27, 729, 19683, 531441, 14348907, 387420489, 10460353203, 282429536481, 7625597484987, 205891132094649];

function decode26(code, len) {
  const ch = new Array(len);
  for (let k = len - 1; k >= 0; k--) { ch[k] = code % 26; code = Math.floor(code / 26); }
  let s = '';
  for (let k = 0; k < len; k++) s += String.fromCharCode(ch[k] + 97);
  return s;
}

function solve(buf) {
  const n = buf.length;

  const t1 = new Int32Array(26);
  const t2 = new Int32Array(676);
  let t3 = null, t4 = null;
  const distinct = []; // (len<<19)|code26 for len<=4, in first-seen order
  const distinctLk = [];

  // mid tier (len 5..12): open addressing on the exact (hi, lo, len) pair
  let mHi = new Int32Array(131072);
  let mLo = new Int32Array(131072);
  let mLenA = new Int32Array(131072);
  let mCounts = new Int32Array(131072);
  let mLk = new Float64Array(131072);
  let mMask = 131071;
  let mSize = 0;
  const mHiList = [], mLoList = [], mLenList = [], mIdxList = [];

  // long tier (len>=13): open addressing on sampled hash + exact slice compare
  let lHash = new Int32Array(8192);
  let lStart = new Int32Array(8192);
  let lLen = new Int32Array(8192);
  let lCount = new Int32Array(8192);
  let lLk = new Float64Array(8192);
  let lMask = 8191;
  let lSize = 0;
  const lDistinct = [];

  let i = 0;
  while (i < n) {
    let b = buf[i];
    if (b < 97 || b > 122) { i++; continue; }
    const start = i;
    // unrolled cascade for the first 4 chars, generic loop for chars 5..12.
    // hi = base-26 code of chars 1..6, lo = base-26 code of chars 7..12,
    // lk = base-27 lexkey accumulator over chars 1..10.
    let hi = b - 97, lo = 0, lk = b - 96, len = 1;
    i++;
    b = buf[i];
    if (b >= 97 && b <= 122) {
      hi = hi * 26 + (b - 97); lk = lk * 27 + (b - 96); len = 2; i++;
      b = buf[i];
      if (b >= 97 && b <= 122) {
        hi = hi * 26 + (b - 97); lk = lk * 27 + (b - 96); len = 3; i++;
        b = buf[i];
        if (b >= 97 && b <= 122) {
          hi = hi * 26 + (b - 97); lk = lk * 27 + (b - 96); len = 4; i++;
          while (len < 12) {
            b = buf[i];
            if (!(b >= 97 && b <= 122)) break;
            if (len < 6) hi = hi * 26 + (b - 97); else lo = lo * 26 + (b - 97);
            if (len < 10) lk = lk * 27 + (b - 96);
            len++; i++;
          }
        }
      }
    }
    lk = lk * POW27[10 - (len < 10 ? len : 10)];
    if (len === 12 && i < n) {
      b = buf[i];
      if (b >= 97 && b <= 122) {
        // long word: JS-scan 24 tail chars, then windowed native memchr
        let tail = 0;
        while (i < n && tail < 24) {
          b = buf[i];
          if (b < 97 || b > 122) break;
          len++; i++; tail++;
        }
        if (tail === 24 && i < n) {
          b = buf[i];
          if (b >= 97 && b <= 122) {
            let end = n;
            let w0 = i;
            while (true) {
              const w1 = w0 + 4096 < n ? w0 + 4096 : n;
              const win = buf.subarray(w0, w1);
              let m = -1;
              let p = win.indexOf(32); if (p >= 0) m = p;
              p = win.indexOf(10); if (p >= 0 && (m < 0 || p < m)) m = p;
              p = win.indexOf(9); if (p >= 0 && (m < 0 || p < m)) m = p;
              p = win.indexOf(13); if (p >= 0 && (m < 0 || p < m)) m = p;
              if (m >= 0) { end = w0 + m; break; }
              if (w1 >= n) { end = n; break; }
              w0 = w1;
            }
            len += end - i;
            i = end;
          }
        }
      }
    }
    if (len <= 4) {
      let tab;
      if (len === 1) tab = t1;
      else if (len === 2) tab = t2;
      else if (len === 3) { if (t3 === null) t3 = new Int32Array(17576); tab = t3; }
      else { if (t4 === null) t4 = new Int32Array(456976); tab = t4; }
      const c = tab[hi] + 1;
      tab[hi] = c;
      if (c === 1) { distinct.push((len << 19) | hi); distinctLk.push(lk); }
    } else if (len <= 12) {
      let hh = Math.imul(hi ^ Math.imul(lo, 31) ^ len, 2654435761);
      let idx = (hh ^ (hh >>> 16)) & mMask;
      while (true) {
        if (mLenA[idx] === 0) {
          mHi[idx] = hi; mLo[idx] = lo; mLenA[idx] = len; mCounts[idx] = 1; mLk[idx] = lk;
          mHiList.push(hi); mLoList.push(lo); mLenList.push(len); mIdxList.push(idx);
          if (++mSize * 10 > mHi.length * 7) {
            const cap = mHi.length * 2;
            const countsSnap = new Int32Array(mHiList.length);
            const lkSnap = new Float64Array(mHiList.length);
            for (let q = 0; q < mHiList.length; q++) { countsSnap[q] = mCounts[mIdxList[q]]; lkSnap[q] = mLk[mIdxList[q]]; }
            mHi = new Int32Array(cap); mLo = new Int32Array(cap); mLenA = new Int32Array(cap);
            mCounts = new Int32Array(cap); mLk = new Float64Array(cap); mMask = cap - 1;
            for (let q = 0; q < mHiList.length; q++) {
              const kh = mHiList[q], kl = mLoList[q], ll = mLenList[q];
              let hh2 = Math.imul(kh ^ Math.imul(kl, 31) ^ ll, 2654435761);
              let ix = (hh2 ^ (hh2 >>> 16)) & mMask;
              while (mLenA[ix] !== 0) ix = (ix + 1) & mMask;
              mHi[ix] = kh; mLo[ix] = kl; mLenA[ix] = ll; mCounts[ix] = countsSnap[q]; mLk[ix] = lkSnap[q]; mIdxList[q] = ix;
            }
          }
          break;
        }
        if (mHi[idx] === hi && mLo[idx] === lo && mLenA[idx] === len) { mCounts[idx]++; break; }
        idx = (idx + 1) & mMask;
      }
    } else {
      // sampled hash: (hi, lo, len) + head/tail/middle bytes.
      // Collisions are harmless: hits are verified byte-exactly below.
      let h = Math.imul(hi ^ Math.imul(lo, 31) ^ len, 2654435761);
      let p = start + 12;
      const q = p + 8 < i ? p + 8 : i;
      for (; p < q; p++) h = Math.imul(h, 31) + buf[p];
      for (p = i - 8; p < i; p++) h = Math.imul(h, 33) + buf[p];
      h = Math.imul(h ^ buf[start + (len >> 1)], 40503) ^ buf[start + (len >> 2)];
      h |= 0;
      let idx = h & lMask;
      let cur = null;
      while (true) {
        if (lLen[idx] === 0) {
          lHash[idx] = h; lStart[idx] = start; lLen[idx] = len; lCount[idx] = 1; lLk[idx] = lk;
          lDistinct.push(idx);
          if (++lSize * 10 > lHash.length * 7) {
            const oH = lHash, oS = lStart, oL = lLen, oC = lCount, oK = lLk;
            const cap = oH.length * 2;
            lHash = new Int32Array(cap); lStart = new Int32Array(cap);
            lLen = new Int32Array(cap); lCount = new Int32Array(cap); lLk = new Float64Array(cap); lMask = cap - 1;
            for (let qq = 0; qq < lDistinct.length; qq++) {
              const oi = lDistinct[qq];
              let ix = oH[oi] & lMask;
              while (lLen[ix] !== 0) ix = (ix + 1) & lMask;
              lHash[ix] = oH[oi]; lStart[ix] = oS[oi]; lLen[ix] = oL[oi]; lCount[ix] = oC[oi]; lLk[ix] = oK[oi];
              lDistinct[qq] = ix;
            }
          }
          break;
        }
        if (lHash[idx] === h && lLen[idx] === len) {
          if (cur === null) cur = buf.subarray(start, i);
          if (cur.equals(buf.subarray(lStart[idx], lStart[idx] + len))) { lCount[idx]++; break; }
        }
        idx = (idx + 1) & lMask;
      }
    }
  }

  // ---- selection via counts array ----
  const tabs = [null, t1, t2, t3, t4];
  const totalDistinct = distinct.length + mHiList.length + lDistinct.length;
  if (totalDistinct === 0) return '';

  const counts = new Int32Array(totalDistinct);
  let pos = 0, max = 0;
  for (let k = 0; k < distinct.length; k++) {
    const key = distinct[k];
    const c = tabs[key >> 19][key & 524287];
    counts[pos++] = c; if (c > max) max = c;
  }
  for (let k = 0; k < mIdxList.length; k++) {
    const c = mCounts[mIdxList[k]];
    counts[pos++] = c; if (c > max) max = c;
  }
  for (let k = 0; k < lDistinct.length; k++) {
    const c = lCount[lDistinct[k]];
    counts[pos++] = c; if (c > max) max = c;
  }

  // finalist slots: hi (code, or start offset when len>12), lo, len, count, lk
  const fHi = [], fLo = [], fLen = [], fCount = [], fLk = [];
  function wordOf(hi, lo, len) {
    if (len <= 6) return decode26(hi, len);
    if (len <= 12) return decode26(hi, 6) + decode26(lo, len - 6);
    return buf.toString('latin1', hi, hi + len);
  }
  // Lex order: lexkey first; on a lexkey tie the first 10 chars are equal, so
  // only a full compare decides (a shorter word is NOT always smaller: two
  // long words can differ past char 10, inside the shorter one). JS string
  // compare is byte order for a-z and puts a true prefix first.
  function candLess(lk, len, hi, lo, tLk, tLen, tHi, tLo, j) {
    if (lk !== tLk[j]) return lk < tLk[j];
    return wordOf(hi, lo, len) < wordOf(tHi[j], tLo[j], tLen[j]);
  }
  function slotLess(tLk, tLen, tHi, tLo, a, b) {
    if (tLk[a] !== tLk[b]) return tLk[a] < tLk[b];
    return wordOf(tHi[a], tLo[a], tLen[a]) < wordOf(tHi[b], tLo[b], tLen[b]);
  }

  if (totalDistinct <= 10) {
    pos = 0;
    for (let k = 0; k < distinct.length; k++) {
      const key = distinct[k], len = key >> 19, code = key & 524287;
      fHi.push(code); fLo.push(0); fLen.push(len); fCount.push(counts[pos++]); fLk.push(distinctLk[k]);
    }
    for (let k = 0; k < mHiList.length; k++) {
      fHi.push(mHiList[k]); fLo.push(mLoList[k]); fLen.push(mLenList[k]); fCount.push(counts[pos++]); fLk.push(mLk[mIdxList[k]]);
    }
    for (let k = 0; k < lDistinct.length; k++) {
      const idx = lDistinct[k];
      fHi.push(lStart[idx]); fLo.push(0); fLen.push(lLen[idx]); fCount.push(counts[pos++]); fLk.push(lLk[idx]);
    }
  } else {
    const hist = new Int32Array(max + 1);
    for (let k = 0; k < totalDistinct; k++) hist[counts[k]]++;
    let above = 0, T = max;
    while (above + hist[T] < 10) { above += hist[T]; T--; }
    const need = 10 - above;
    const tLk = [], tLen = [], tHi = [], tLo = [];
    let worstIdx = -1;
    pos = 0;
    for (let k = 0; k < distinct.length; k++) {
      const c = counts[pos++];
      if (c < T) continue;
      const key = distinct[k], len = key >> 19, code = key & 524287;
      const lk = distinctLk[k];
      if (c > T) { fHi.push(code); fLo.push(0); fLen.push(len); fCount.push(c); fLk.push(lk); }
      else if (tLk.length < need) {
        tLk.push(lk); tLen.push(len); tHi.push(code); tLo.push(0);
        if (worstIdx < 0 || slotLess(tLk, tLen, tHi, tLo, worstIdx, tLk.length - 1)) worstIdx = tLk.length - 1;
      } else if (lk < tLk[worstIdx] || (lk === tLk[worstIdx] && candLess(lk, len, code, 0, tLk, tLen, tHi, tLo, worstIdx))) {
        tLk[worstIdx] = lk; tLen[worstIdx] = len; tHi[worstIdx] = code; tLo[worstIdx] = 0;
        worstIdx = 0;
        for (let j = 1; j < tLk.length; j++) if (slotLess(tLk, tLen, tHi, tLo, worstIdx, j)) worstIdx = j;
      }
    }
    for (let k = 0; k < mHiList.length; k++) {
      const c = counts[pos++];
      if (c < T) continue;
      const hi = mHiList[k], lo = mLoList[k], len = mLenList[k];
      const lk = mLk[mIdxList[k]];
      if (c > T) { fHi.push(hi); fLo.push(lo); fLen.push(len); fCount.push(c); fLk.push(lk); }
      else if (tLk.length < need) {
        tLk.push(lk); tLen.push(len); tHi.push(hi); tLo.push(lo);
        if (worstIdx < 0 || slotLess(tLk, tLen, tHi, tLo, worstIdx, tLk.length - 1)) worstIdx = tLk.length - 1;
      } else if (lk < tLk[worstIdx] || (lk === tLk[worstIdx] && candLess(lk, len, hi, lo, tLk, tLen, tHi, tLo, worstIdx))) {
        tLk[worstIdx] = lk; tLen[worstIdx] = len; tHi[worstIdx] = hi; tLo[worstIdx] = lo;
        worstIdx = 0;
        for (let j = 1; j < tLk.length; j++) if (slotLess(tLk, tLen, tHi, tLo, worstIdx, j)) worstIdx = j;
      }
    }
    for (let k = 0; k < lDistinct.length; k++) {
      const c = counts[pos++];
      if (c < T) continue;
      const idx = lDistinct[k];
      const hi = lStart[idx], len = lLen[idx];
      const lk = lLk[idx];
      if (c > T) { fHi.push(hi); fLo.push(0); fLen.push(len); fCount.push(c); fLk.push(lk); }
      else if (tLk.length < need) {
        tLk.push(lk); tLen.push(len); tHi.push(hi); tLo.push(0);
        if (worstIdx < 0 || slotLess(tLk, tLen, tHi, tLo, worstIdx, tLk.length - 1)) worstIdx = tLk.length - 1;
      } else if (lk < tLk[worstIdx] || (lk === tLk[worstIdx] && candLess(lk, len, hi, 0, tLk, tLen, tHi, tLo, worstIdx))) {
        tLk[worstIdx] = lk; tLen[worstIdx] = len; tHi[worstIdx] = hi; tLo[worstIdx] = 0;
        worstIdx = 0;
        for (let j = 1; j < tLk.length; j++) if (slotLess(tLk, tLen, tHi, tLo, worstIdx, j)) worstIdx = j;
      }
    }
    for (let j = 0; j < tLk.length; j++) {
      fHi.push(tHi[j]); fLo.push(tLo[j]); fLen.push(tLen[j]); fCount.push(T); fLk.push(tLk[j]);
    }
  }

  // sort finalists (<=10): count desc, lex asc — insertion sort on indices
  const order = [];
  for (let k = 0; k < fHi.length; k++) order.push(k);
  for (let a = 1; a < order.length; a++) {
    const cur = order[a];
    let b2 = a - 1;
    while (b2 >= 0) {
      const o = order[b2];
      let before;
      if (fCount[cur] !== fCount[o]) before = fCount[cur] > fCount[o];
      else if (fLk[cur] !== fLk[o]) before = fLk[cur] < fLk[o];
      else before = wordOf(fHi[cur], fLo[cur], fLen[cur]) < wordOf(fHi[o], fLo[o], fLen[o]);
      if (!before) break;
      order[b2 + 1] = o;
      b2--;
    }
    order[b2 + 1] = cur;
  }
  let out = '';
  for (const k of order) out += wordOf(fHi[k], fLo[k], fLen[k]) + ' ' + fCount[k] + '\n';
  return out;
}

// ---- I/O: /input/<id>.in -> /output/<id>.out (env dirs honoured) ----
const IN_DIR = process.env.MAKEFUN_INPUT_DIR || '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR || '/output';
let names = null;
try { names = readdirSync(IN_DIR); } catch { names = null; }
if (names && names.length > 0) {
  const name = names.find(x => x.endsWith('.in')) || names[0];
  const id = name.endsWith('.in') ? name.slice(0, -3) : name;
  const buf = readFileSync(IN_DIR + '/' + name);
  writeFileSync(OUT_DIR + '/' + id + '.out', solve(buf));
} else {
  // fallback only when no input file exists (never in grading)
  const buf = readFileSync(0);
  process.stdout.write(solve(buf));
}
