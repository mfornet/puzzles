import type { Coord, GameId, Marks, PuzzleData, Rule } from './types';

/**
 * A puzzle compiled for checking and solving: the TS twin of Lean's `Lookahead.Rules` for one
 * spec, plus the game's contradiction rules. Items are numbered `0 .. nItems - 1` in the same
 * order as Lean's `bit`.
 */
export interface Model {
  readonly game: GameId;
  readonly puzzle: PuzzleData;
  readonly nItems: number;
  /** Items forced on / off when item `i` is set to `v` (`Rules.onMask` / `offMask`). */
  forcedOn(i: number, v: boolean): readonly number[];
  forcedOff(i: number, v: boolean): readonly number[];
  /** The givens, set in this order from no marks (`Rules.givens`). */
  readonly givens: readonly (readonly [number, boolean])[];
  /** Strategies try placing (value `true`) before eliminating. */
  readonly preferOn: boolean;

  coord(i: number): Coord;
  /** The item at coordinates `c`, or `null` if they are out of range. */
  item(c: Coord): number | null;
  /** How the board names item `i` set to `v`, e.g. `b3=4`, `b3≠4`, `b3=●`. */
  label(i: number, v: boolean): string;

  /** A broken game rule in `m` (not `overlap`, which is generic), or `null`. */
  findRule(m: Marks): Rule | null;
  /** Does the game rule `r` hold in `m`? (Mirrors the Lean `check`.) */
  checkRule(m: Marks, r: Rule): boolean;
  /** Is `r` a well-formed rule of this game (name and argument count)? */
  ruleShape(r: Rule): boolean;
  describeRule(r: Rule): string;
  /** Cells to highlight for rule `r` (cell index = r * cols + c). */
  ruleCells(r: Rule): number[];
  /** The cell of item `i`. */
  cellOf(i: number): number;

  /** The assignment spelled by `m` if every cell is decided, else `null`. */
  gridOf(m: Marks): string | null;
  /** Is `g` a well-formed grid string and a valid solution? */
  valid(g: string): boolean;
  /** The value of item `i` in the grid `g` (Lean's `enc f i`). */
  enc(g: string, i: number): boolean;

  /** An item to branch on when searching, or `null` if every item is marked. */
  pickBranch(m: Marks): number | null;
}

export interface GameDef {
  readonly id: GameId;
  readonly name: string;
  /** Compile a puzzle. Throws on a malformed spec. */
  compile(p: PuzzleData): Model;
  /** A puzzle with no clues. */
  empty(rows: number, cols: number): PuzzleData;
  /** Allowed sizes (`rows`, `cols`). */
  readonly sizes: readonly (readonly [number, number])[];
}
