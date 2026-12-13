'use strict';
// Bashicu Matrix System, version 4 (BM4).
// This follows the reference definition used by Goucher's z2_eq_bm4 and by
// hzyhhzy's bms-bounds (YesMetaZFC.BMS.expand):
//   * a matrix is a list of columns; every column has the same length;
//   * parent(0, A, c)   = the greatest p < c with A[p][0] < A[c][0];
//   * parent(r+1, A, c) = the greatest strict r-ancestor p of c with A[p][r+1] < A[c][r+1];
//   * m0 = the greatest row in which the last column has a parent;
//   * A[n] = good part ++ B_0 ++ B_1 ++ ... ++ B_n, then common zero rows are trimmed.
// So A[0] deletes the last column and A[n] has (length - 1) + n * (bad part length) columns.

function height(A) { return A.length === 0 ? 0 : A[0].length; }

function pad(A, h) {
  return A.map(c => { const d = c.slice(); while (d.length < h) d.push(0); return d; });
}

// Remove common trailing zero rows.
function trim(A) {
  if (A.length === 0) return [];
  let h = Math.max(...A.map(c => c.length));
  A = pad(A, h);
  while (h > 0 && A.every(c => c[h - 1] === 0)) h--;
  return A.map(c => c.slice(0, h));
}

// parents[r][c] = parent of column c in row r, or -1.
function parents(A) {
  const h = height(A), m = A.length, P = [];
  for (let r = 0; r < h; r++) {
    const row = new Array(m).fill(-1);
    for (let c = 0; c < m; c++) {
      if (r === 0) {
        for (let q = c - 1; q >= 0; q--) if (A[q][0] < A[c][0]) { row[c] = q; break; }
      } else {
        for (let q = P[r - 1][c]; q !== -1; q = P[r - 1][q]) if (A[q][r] < A[c][r]) { row[c] = q; break; }
      }
    }
    P.push(row);
  }
  return P;
}

function isAncestor(P, r, anc, c) {
  for (let q = P[r][c]; q !== -1; q = P[r][q]) if (q === anc) return true;
  return false;
}

// The greatest row in which the last column has a parent, or -1.
function maximalParentRow(A, P = parents(A)) {
  const x = A.length - 1;
  for (let r = height(A) - 1; r >= 0; r--) if (P[r][x] !== -1) return r;
  return -1;
}

// Returns {root, row} of the expansion of A, or null when A[n] deletes the last column.
function badRoot(A, P = parents(A)) {
  if (A.length === 0) return null;
  const t = maximalParentRow(A, P);
  if (t === -1) return null;
  return { root: P[t][A.length - 1], row: t };
}

function expand(A, n) {
  if (A.length === 0) return [];
  const P = parents(A), x = A.length - 1, br = badRoot(A, P);
  if (br === null) return trim(A.slice(0, x).map(c => c.slice()));
  const b = br.root, m0 = br.row, last = A[x], first = A[b];
  const out = A.slice(0, b).map(c => c.slice());
  for (let k = 0; k <= n; k++) {
    for (let j = 0; j < x - b; j++) {
      const src = A[b + j];
      out.push(src.map((v, r) => {
        const asc = r < m0 && (j === 0 || isAncestor(P, r, b, b + j));
        return asc ? v + k * Math.max(0, last[r] - first[r]) : v;
      }));
    }
  }
  return trim(out);
}

function seed(h) { return [new Array(h).fill(0), new Array(h).fill(1)]; }

function key(A) { return JSON.stringify(trim(A)); }

function show(A) { return A.map(c => '(' + c.join(',') + ')').join(''); }

// Lexicographic comparison of matrices: columns from the left; a column is
// compared row by row from row 0, with missing rows read as 0; a proper prefix is smaller.
function compare(A, B) {
  const h = Math.max(height(A), height(B));
  A = pad(A, h); B = pad(B, h);
  for (let i = 0; i < Math.min(A.length, B.length); i++)
    for (let r = 0; r < h; r++) if (A[i][r] !== B[i][r]) return A[i][r] - B[i][r];
  return A.length - B.length;
}

module.exports = { height, pad, trim, parents, isAncestor, maximalParentRow, badRoot, expand, seed, key, show, compare };
