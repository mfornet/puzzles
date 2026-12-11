import type { GameDef, Model } from '../core/game';
import { OFF, ON, type Coord, type Marks, type PuzzleData, type Rule } from '../core/types';

/**
 * Sudoku, as in `Puzzles/Sudoku/Solving.lean`. Item `((r, x), d)` (d = 0..8 internally, 1..9 in
 * JSON) is bit `(r * 9 + x) * 9 + d`. Placing a digit switches off the other digits of its cell
 * and the digit in the rest of its row, column and box (`relatedMask`).
 *
 * Rules (JSON args, digits 1..9):
 * - `noDigit [r, x]`: every digit of cell (r, x) is off;
 * - `rowMissing [r, d]`, `colMissing [x, d]`, `boxMissing [b, d]`: d is off everywhere in the unit;
 * - `peersClash [r1, x1, r2, x2, d]`: two peers hold d.
 */

export const bit = (r: number, x: number, d: number) => (r * 9 + x) * 9 + d;
export const boxOf = (r: number, x: number) => Math.floor(r / 3) * 3 + Math.floor(x / 3);
const COLS = 'abcdefghi';

export const cellName = (r: number, x: number) => `${COLS[x]}${r + 1}`;

/** Clue digits 0..9 (0 = empty) from the 81-character spec. Anything not 1-9 is empty. */
export function parseClues(spec: string): number[] {
  const out: number[] = [];
  for (let k = 0; k < 81; k++) {
    const ch = spec[k];
    out.push(ch !== undefined && ch >= '1' && ch <= '9' ? ch.charCodeAt(0) - 48 : 0);
  }
  return out;
}

export function printClues(clues: number[]): string {
  return clues.map((d) => (d ? String(d) : '.')).join('');
}

const related: number[][] = [];
for (let r = 0; r < 9; r++)
  for (let x = 0; x < 9; x++)
    for (let d = 0; d < 9; d++) {
      const s = new Set<number>();
      for (let e = 0; e < 9; e++) s.add(bit(r, x, e));
      for (let k = 0; k < 9; k++) {
        s.add(bit(r, k, d));
        s.add(bit(k, x, d));
      }
      const br = Math.floor(r / 3) * 3;
      const bx = Math.floor(x / 3) * 3;
      for (let i = 0; i < 3; i++) for (let j = 0; j < 3; j++) s.add(bit(br + i, bx + j, d));
      s.delete(bit(r, x, d));
      related.push([...s].sort((a, b) => a - b));
    }

/** Cells of each unit: rows 0..8, columns 9..17, boxes 18..26. */
const units: number[][] = [];
for (let r = 0; r < 9; r++) units.push([...Array(9)].map((_, x) => r * 9 + x));
for (let x = 0; x < 9; x++) units.push([...Array(9)].map((_, r) => r * 9 + x));
for (let b = 0; b < 9; b++)
  units.push([...Array(9)].map((_, k) => (Math.floor(b / 3) * 3 + Math.floor(k / 3)) * 9 + (b % 3) * 3 + (k % 3)));

const peers = (a: number, b: number) => {
  const [ra, xa, rb, xb] = [Math.floor(a / 9), a % 9, Math.floor(b / 9), b % 9];
  return a !== b && (ra === rb || xa === xb || boxOf(ra, xa) === boxOf(rb, xb));
};

const EMPTY: readonly number[] = [];
const fin9 = (n: number) => Number.isInteger(n) && n >= 0 && n < 9;
const dig = (n: number) => Number.isInteger(n) && n >= 1 && n <= 9;

const SHAPES: Record<string, (a: number[]) => boolean> = {
  noDigit: (a) => a.length === 2 && fin9(a[0]) && fin9(a[1]),
  rowMissing: (a) => a.length === 2 && fin9(a[0]) && dig(a[1]),
  colMissing: (a) => a.length === 2 && fin9(a[0]) && dig(a[1]),
  boxMissing: (a) => a.length === 2 && fin9(a[0]) && dig(a[1]),
  peersClash: (a) => a.length === 5 && fin9(a[0]) && fin9(a[1]) && fin9(a[2]) && fin9(a[3]) && dig(a[4]),
};

function compile(p: PuzzleData): Model {
  if (p.rows !== 9 || p.cols !== 9) throw new Error('sudoku: only 9×9 is supported');
  const clues = parseClues(p.spec);
  const givens: [number, boolean][] = [];
  clues.forEach((d, k) => {
    if (d) givens.push([bit(Math.floor(k / 9), k % 9, d - 1), true]);
  });
  const off = (m: Marks, i: number) => (m[i] & OFF) !== 0;
  const on = (m: Marks, i: number) => (m[i] & ON) !== 0;
  const unitMissing = (m: Marks, u: number, d: number) => units[u].every((k) => off(m, k * 9 + d));

  return {
    game: 'sudoku',
    puzzle: p,
    nItems: 729,
    givens,
    preferOn: true,
    forcedOn: () => EMPTY,
    forcedOff: (i, v) => (v ? related[i] : EMPTY),
    coord: (i) => [Math.floor(i / 81), Math.floor(i / 9) % 9, (i % 9) + 1],
    item: (c: Coord) =>
      c.length === 3 && fin9(c[0]) && fin9(c[1]) && dig(c[2]) ? bit(c[0], c[1], c[2] - 1) : null,
    label: (i, v) => `${cellName(Math.floor(i / 81), Math.floor(i / 9) % 9)}${v ? '=' : '≠'}${(i % 9) + 1}`,
    cellOf: (i) => Math.floor(i / 9),

    findRule(m) {
      for (let k = 0; k < 81; k++) {
        let all = true;
        for (let d = 0; d < 9 && all; d++) all = off(m, k * 9 + d);
        if (all) return { rule: 'noDigit', args: [Math.floor(k / 9), k % 9] };
      }
      const names = ['rowMissing', 'colMissing', 'boxMissing'];
      for (let u = 0; u < 27; u++)
        for (let d = 0; d < 9; d++)
          if (unitMissing(m, u, d)) return { rule: names[Math.floor(u / 9)], args: [u % 9, d + 1] };
      // Two peers on with the same digit. (Placing a digit marks its peers off, so this usually
      // shows up as an overlap first.)
      for (let u = 0; u < 27; u++)
        for (let d = 0; d < 9; d++) {
          let a = -1;
          for (const k of units[u]) {
            if (!on(m, k * 9 + d)) continue;
            if (a < 0) a = k;
            else return { rule: 'peersClash', args: [Math.floor(a / 9), a % 9, Math.floor(k / 9), k % 9, d + 1] };
          }
        }
      return null;
    },
    ruleShape: (r) => r.rule in SHAPES && SHAPES[r.rule](r.args),
    checkRule(m, r) {
      const a = r.args;
      switch (r.rule) {
        case 'noDigit':
          return [...Array(9)].every((_, d) => off(m, bit(a[0], a[1], d)));
        case 'rowMissing':
          return unitMissing(m, a[0], a[1] - 1);
        case 'colMissing':
          return unitMissing(m, 9 + a[0], a[1] - 1);
        case 'boxMissing':
          return unitMissing(m, 18 + a[0], a[1] - 1);
        case 'peersClash':
          return (
            peers(a[0] * 9 + a[1], a[2] * 9 + a[3]) &&
            on(m, bit(a[0], a[1], a[4] - 1)) &&
            on(m, bit(a[2], a[3], a[4] - 1))
          );
      }
      return false;
    },
    describeRule(r: Rule) {
      const a = r.args;
      switch (r.rule) {
        case 'noDigit':
          return `${cellName(a[0], a[1])} has no digit left`;
        case 'rowMissing':
          return `row ${a[0] + 1} has no place for ${a[1]}`;
        case 'colMissing':
          return `column ${COLS[a[0]]} has no place for ${a[1]}`;
        case 'boxMissing':
          return `box ${a[0] + 1} has no place for ${a[1]}`;
        case 'peersClash':
          return `${cellName(a[0], a[1])} and ${cellName(a[2], a[3])} both hold ${a[4]}`;
      }
      return r.rule;
    },
    ruleCells(r) {
      const a = r.args;
      switch (r.rule) {
        case 'noDigit':
          return [a[0] * 9 + a[1]];
        case 'rowMissing':
          return units[a[0]];
        case 'colMissing':
          return units[9 + a[0]];
        case 'boxMissing':
          return units[18 + a[0]];
        case 'peersClash':
          return [a[0] * 9 + a[1], a[2] * 9 + a[3]];
      }
      return [];
    },

    gridOf(m) {
      let s = '';
      for (let k = 0; k < 81; k++) {
        let found = 0;
        for (let d = 0; d < 9; d++) if (on(m, k * 9 + d)) { found = d + 1; break; }
        if (!found) return null;
        s += found;
      }
      return s;
    },
    valid(g) {
      if (g.length !== 81 || !/^[1-9]+$/.test(g)) return false;
      for (let k = 0; k < 81; k++) if (clues[k] && clues[k] !== g.charCodeAt(k) - 48) return false;
      for (const u of units) {
        const seen = new Set(u.map((k) => g[k]));
        if (seen.size !== 9) return false;
      }
      return true;
    },
    enc: (g, i) => g.charCodeAt(Math.floor(i / 9)) - 49 === i % 9,

    pickBranch(m) {
      let best = -1;
      let bestCount = 10;
      for (let k = 0; k < 81; k++) {
        let count = 0;
        let placed = false;
        let first = -1;
        for (let d = 0; d < 9; d++) {
          const b = m[k * 9 + d];
          if (b & ON) placed = true;
          else if (b === 0) {
            count++;
            if (first < 0) first = k * 9 + d;
          }
        }
        if (placed || count === 0) continue;
        if (count < bestCount) {
          bestCount = count;
          best = first;
          if (count <= 1) break;
        }
      }
      if (best >= 0) return best;
      for (let i = 0; i < 729; i++) if (m[i] === 0) return i;
      return null;
    },
  };
}

export const sudoku: GameDef = {
  id: 'sudoku',
  name: 'Sudoku',
  compile,
  empty: () => ({ game: 'sudoku', rows: 9, cols: 9, spec: '.'.repeat(81), meta: {} }),
  sizes: [[9, 9]],
};

export { units as sudokuUnits };
