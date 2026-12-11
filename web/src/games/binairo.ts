import type { GameDef, Model } from '../core/game';
import { OFF, ON, type Coord, type Marks, type PuzzleData, type Rule } from '../core/types';

/**
 * Binairo+, as in `Puzzles/Binairo/*.lean`. Item = cell `(r, c)`, bit `r * cols + c`, on when
 * black. Setting a cell forces nothing.
 *
 * Rules (JSON args; colors and signs as 0/1, sign 1 = `=`, 0 = `x`):
 * - `right [r, c, v, a, b]`: the sign `v` between (r, c) and (r, c+1) is broken, they are
 *   marked `a`, `b`; `down [r, c, v, a, b]` the same with (r+1, c);
 * - `threeRow [r, c, v]`, `threeCol [r, c, v]`: three cells in a line marked `v`;
 * - `rowExcess [r, v]`, `colExcess [c, v]`: more than half of the line is marked `v`.
 */

export interface BinairoSpec {
  rows: number;
  cols: number;
  /** Per cell: 1 black, 0 white, -1 empty. */
  given: number[];
  /** Per cell, the sign to the right / below: 1 `=`, 0 `x`, -1 none. */
  right: number[];
  down: number[];
}

const COLS = 'abcdefghijklmnopqrstuvwxyz';
export const cellName = (r: number, c: number) => `${COLS[c]}${r + 1}`;

/** Read a picture exactly like Lean's `Packed.scan` / `Spec.ofPacked`. */
export function parsePicture(rows: number, cols: number, s: string): BinairoSpec {
  const n = rows * cols;
  const black = new Uint8Array(n), white = new Uint8Array(n);
  const sameR = new Uint8Array(n), diffR = new Uint8Array(n);
  const sameD = new Uint8Array(n), diffD = new Uint8Array(n);
  let line = 0, col = 0, inLine = false;
  for (const ch of s) {
    if (ch === '\n') {
      if (inLine) line++;
      col = 0;
      inLine = false;
    } else if (inLine) {
      const r = Math.floor(line / 2), c = Math.floor(col / 2);
      if (r < rows && c < cols) {
        const b = r * cols + c;
        const isX = ch === 'x' || ch === 'X' || ch === '×';
        if (line % 2 === 0) {
          if (col % 2 === 0) {
            if (ch === '1') black[b] = 1;
            else if (ch === '0') white[b] = 1;
          } else if (ch === '=') sameR[b] = 1;
          else if (isX) diffR[b] = 1;
        } else if (col % 2 === 0) {
          if (ch === '=') sameD[b] = 1;
          else if (isX) diffD[b] = 1;
        }
      }
      col++;
    } else if (ch === '|') {
      inLine = true;
      col = 0;
    }
  }
  const read = (t: Uint8Array, f: Uint8Array) => [...Array(n)].map((_, b) => (t[b] ? 1 : f[b] ? 0 : -1));
  return { rows, cols, given: read(black, white), right: read(sameR, diffR), down: read(sameD, diffD) };
}

/** Print a spec as a picture that `parsePicture` (and Lean) read back the same. */
export function printPicture(s: BinairoSpec): string {
  const lines: string[] = [];
  const sign = (v: number) => (v === 1 ? '=' : v === 0 ? 'x' : ' ');
  for (let r = 0; r < s.rows; r++) {
    let a = '|';
    for (let c = 0; c < s.cols; c++) {
      const g = s.given[r * s.cols + c];
      a += g === 1 ? '1' : g === 0 ? '0' : '.';
      if (c + 1 < s.cols) a += sign(s.right[r * s.cols + c]);
    }
    lines.push(a.trimEnd());
    if (r + 1 < s.rows) {
      let b = '|';
      for (let c = 0; c < s.cols; c++) {
        b += sign(s.down[r * s.cols + c]);
        if (c + 1 < s.cols) b += ' ';
      }
      lines.push(b.trimEnd());
    }
  }
  return lines.join('\n') + '\n';
}

const EMPTY: readonly number[] = [];
const isBit = (v: number) => v === 0 || v === 1;

function compile(p: PuzzleData): Model {
  const { rows, cols } = p;
  if (!Number.isInteger(rows) || !Number.isInteger(cols) || rows < 2 || cols < 2 || rows > 26 || cols > 26)
    throw new Error('binairo: bad size');
  const s = parsePicture(rows, cols, p.spec);
  const n = rows * cols;
  const at = (r: number, c: number) => r * cols + c;
  const givens: [number, boolean][] = [];
  for (let b = 0; b < n; b++) if (s.given[b] >= 0) givens.push([b, s.given[b] === 1]);

  const markedV = (m: Marks, b: number, v: boolean) => (m[b] & (v ? ON : OFF)) !== 0;
  const fr = (k: number) => Number.isInteger(k) && k >= 0 && k < rows;
  const fc = (k: number) => Number.isInteger(k) && k >= 0 && k < cols;

  const SHAPES: Record<string, (a: number[]) => boolean> = {
    right: (a) => a.length === 5 && fr(a[0]) && fc(a[1]) && a[1] + 1 < cols && isBit(a[2]) && isBit(a[3]) && isBit(a[4]),
    down: (a) => a.length === 5 && fr(a[0]) && fc(a[1]) && a[0] + 1 < rows && isBit(a[2]) && isBit(a[3]) && isBit(a[4]),
    threeRow: (a) => a.length === 3 && fr(a[0]) && fc(a[1]) && a[1] + 2 < cols && isBit(a[2]),
    threeCol: (a) => a.length === 3 && fr(a[0]) && fc(a[1]) && a[0] + 2 < rows && isBit(a[2]),
    rowExcess: (a) => a.length === 2 && fr(a[0]) && isBit(a[1]),
    colExcess: (a) => a.length === 2 && fc(a[0]) && isBit(a[1]),
  };

  const checkRule = (m: Marks, r: Rule): boolean => {
    const a = r.args;
    switch (r.rule) {
      case 'right':
      case 'down': {
        const [rr, c, v, x, y] = a;
        const other = r.rule === 'right' ? at(rr, c + 1) : at(rr + 1, c);
        const sign = r.rule === 'right' ? s.right[at(rr, c)] : s.down[at(rr, c)];
        return sign === v && markedV(m, at(rr, c), x === 1) && markedV(m, other, y === 1) && (x === y) === (v !== 1);
      }
      case 'threeRow':
        return [0, 1, 2].every((k) => markedV(m, at(a[0], a[1] + k), a[2] === 1));
      case 'threeCol':
        return [0, 1, 2].every((k) => markedV(m, at(a[0] + k, a[1]), a[2] === 1));
      case 'rowExcess': {
        let k = 0;
        for (let c = 0; c < cols; c++) if (markedV(m, at(a[0], c), a[1] === 1)) k++;
        return cols < 2 * k;
      }
      case 'colExcess': {
        let k = 0;
        for (let r2 = 0; r2 < rows; r2++) if (markedV(m, at(r2, a[0]), a[1] === 1)) k++;
        return rows < 2 * k;
      }
    }
    return false;
  };

  /** The color a cell is marked, or -1. (Overlaps are found before game rules.) */
  const color = (m: Marks, b: number) => (m[b] & ON ? 1 : m[b] & OFF ? 0 : -1);

  return {
    game: 'binairo',
    puzzle: p,
    nItems: n,
    givens,
    preferOn: false,
    forcedOn: () => EMPTY,
    forcedOff: () => EMPTY,
    coord: (i) => [Math.floor(i / cols), i % cols],
    item: (c: Coord) => (c.length === 2 && fr(c[0]) && fc(c[1]) ? at(c[0], c[1]) : null),
    label: (i, v) => `${cellName(Math.floor(i / cols), i % cols)}=${v ? 'black' : 'white'}`,
    cellOf: (i) => i,

    findRule(m) {
      for (let r = 0; r < rows; r++)
        for (let c = 0; c < cols; c++) {
          const x = color(m, at(r, c));
          if (x < 0) continue;
          const sr = s.right[at(r, c)];
          if (sr >= 0 && c + 1 < cols) {
            const y = color(m, at(r, c + 1));
            if (y >= 0 && (x === y) !== (sr === 1)) return { rule: 'right', args: [r, c, sr, x, y] };
          }
          const sd = s.down[at(r, c)];
          if (sd >= 0 && r + 1 < rows) {
            const y = color(m, at(r + 1, c));
            if (y >= 0 && (x === y) !== (sd === 1)) return { rule: 'down', args: [r, c, sd, x, y] };
          }
        }
      for (let r = 0; r < rows; r++)
        for (let c = 0; c < cols; c++) {
          const x = color(m, at(r, c));
          if (x < 0) continue;
          if (c + 2 < cols && color(m, at(r, c + 1)) === x && color(m, at(r, c + 2)) === x)
            return { rule: 'threeRow', args: [r, c, x] };
          if (r + 2 < rows && color(m, at(r + 1, c)) === x && color(m, at(r + 2, c)) === x)
            return { rule: 'threeCol', args: [r, c, x] };
        }
      for (const v of [1, 0]) {
        for (let r = 0; r < rows; r++) {
          let k = 0;
          for (let c = 0; c < cols; c++) if (color(m, at(r, c)) === v) k++;
          if (cols < 2 * k) return { rule: 'rowExcess', args: [r, v] };
        }
        for (let c = 0; c < cols; c++) {
          let k = 0;
          for (let r = 0; r < rows; r++) if (color(m, at(r, c)) === v) k++;
          if (rows < 2 * k) return { rule: 'colExcess', args: [c, v] };
        }
      }
      return null;
    },
    ruleShape: (r) => r.rule in SHAPES && SHAPES[r.rule](r.args),
    checkRule,
    describeRule(r) {
      const a = r.args;
      const col = (v: number) => (v === 1 ? 'black' : 'white');
      switch (r.rule) {
        case 'right':
          return `${a[2] === 1 ? '=' : '×'} between ${cellName(a[0], a[1])} and ${cellName(a[0], a[1] + 1)} is broken`;
        case 'down':
          return `${a[2] === 1 ? '=' : '×'} between ${cellName(a[0], a[1])} and ${cellName(a[0] + 1, a[1])} is broken`;
        case 'threeRow':
          return `three ${col(a[2])} in a row from ${cellName(a[0], a[1])}`;
        case 'threeCol':
          return `three ${col(a[2])} in a column from ${cellName(a[0], a[1])}`;
        case 'rowExcess':
          return `row ${a[0] + 1} has too many ${col(a[1])}`;
        case 'colExcess':
          return `column ${COLS[a[0]]} has too many ${col(a[1])}`;
      }
      return r.rule;
    },
    ruleCells(r) {
      const a = r.args;
      switch (r.rule) {
        case 'right':
          return [at(a[0], a[1]), at(a[0], a[1] + 1)];
        case 'down':
          return [at(a[0], a[1]), at(a[0] + 1, a[1])];
        case 'threeRow':
          return [0, 1, 2].map((k) => at(a[0], a[1] + k));
        case 'threeCol':
          return [0, 1, 2].map((k) => at(a[0] + k, a[1]));
        case 'rowExcess':
          return [...Array(cols)].map((_, c) => at(a[0], c));
        case 'colExcess':
          return [...Array(rows)].map((_, r2) => at(r2, a[0]));
      }
      return [];
    },

    gridOf(m) {
      let g = '';
      for (let b = 0; b < n; b++) {
        if (m[b] & ON) g += '1';
        else if (m[b] & OFF) g += '0';
        else return null;
      }
      return g;
    },
    valid(g) {
      if (g.length !== n || !/^[01]+$/.test(g)) return false;
      const f = (r: number, c: number) => g.charCodeAt(at(r, c)) - 48;
      for (let b = 0; b < n; b++) if (s.given[b] >= 0 && s.given[b] !== g.charCodeAt(b) - 48) return false;
      for (let r = 0; r < rows; r++)
        for (let c = 0; c < cols; c++) {
          const sr = s.right[at(r, c)];
          if (sr >= 0 && c + 1 < cols && (f(r, c) === f(r, c + 1)) !== (sr === 1)) return false;
          const sd = s.down[at(r, c)];
          if (sd >= 0 && r + 1 < rows && (f(r, c) === f(r + 1, c)) !== (sd === 1)) return false;
          if (c + 2 < cols && f(r, c) === f(r, c + 1) && f(r, c + 1) === f(r, c + 2)) return false;
          if (r + 2 < rows && f(r, c) === f(r + 1, c) && f(r + 1, c) === f(r + 2, c)) return false;
        }
      for (let r = 0; r < rows; r++) {
        let k = 0;
        for (let c = 0; c < cols; c++) k += f(r, c);
        if (2 * k !== cols) return false;
      }
      for (let c = 0; c < cols; c++) {
        let k = 0;
        for (let r = 0; r < rows; r++) k += f(r, c);
        if (2 * k !== rows) return false;
      }
      return true;
    },
    enc: (g, i) => g[i] === '1',

    pickBranch(m) {
      // The unknown cell whose row and column are the most decided.
      let best = -1, bestScore = -1;
      const rowK = new Array(rows).fill(0), colK = new Array(cols).fill(0);
      for (let b = 0; b < n; b++)
        if (m[b]) {
          rowK[Math.floor(b / cols)]++;
          colK[b % cols]++;
        }
      for (let b = 0; b < n; b++)
        if (m[b] === 0) {
          const sc = rowK[Math.floor(b / cols)] + colK[b % cols];
          if (sc > bestScore) {
            bestScore = sc;
            best = b;
          }
        }
      return best >= 0 ? best : null;
    },
  };
}

export function emptyBinairo(rows: number, cols: number): BinairoSpec {
  const n = rows * cols;
  return { rows, cols, given: new Array(n).fill(-1), right: new Array(n).fill(-1), down: new Array(n).fill(-1) };
}

export const binairo: GameDef = {
  id: 'binairo',
  name: 'Binairo+',
  compile,
  empty: (rows, cols) => ({ game: 'binairo', rows, cols, spec: printPicture(emptyBinairo(rows, cols)), meta: {} }),
  sizes: [[4, 4], [6, 6], [8, 8], [10, 10], [12, 12], [14, 14]],
};
