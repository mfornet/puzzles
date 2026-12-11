import type { Model } from '../core/game';
import { checkSolved, findContra, setInPlace, setItem } from '../core/marks';
import type { Marks, Rule } from '../core/types';

/** Item `item` must be `value`: setting it the other way breaks `rule` at once. */
export interface ForcedStep {
  item: number;
  value: boolean;
  rule: Rule;
}

/**
 * Forced moves: depth-1 lookahead, repeated until nothing changes. Each step is a split whose
 * refuted side closes with a trivial rule. Placements (value `true`) come first when the game
 * prefers them (sudoku singles); eliminations only when no placement is left.
 */
export function forcedSteps(
  model: Model,
  start: Marks,
  opts: { max?: number; deadline?: number } = {},
): ForcedStep[] {
  const max = opts.max ?? 100000;
  const deadline = opts.deadline ?? Infinity;
  const m = start.slice();
  const steps: ForcedStep[] = [];
  if (findContra(model, m)) return steps;
  const phases: boolean[][] = model.preferOn ? [[true], [false]] : [[true, false]];

  // Try item `i`; returns true if a step was taken.
  const tryItem = (i: number, values: boolean[]): boolean => {
    for (const v of values) {
      const r = findContra(model, setItem(model, m, i, !v));
      if (r) {
        steps.push({ item: i, value: v, rule: r });
        setInPlace(model, m, i, v);
        return true;
      }
    }
    return false;
  };

  for (;;) {
    let progress = false;
    for (let p = 0; p < phases.length && !progress; p++) {
      // Sweep the first phase completely; later phases stop at their first step, then go back.
      for (let i = 0; i < model.nItems; i++) {
        if (m[i] !== 0) continue;
        if (tryItem(i, phases[p])) {
          progress = true;
          if (steps.length >= max || findContra(model, m)) return steps;
          if (p > 0) break;
        }
        if ((i & 63) === 0 && performance.now() > deadline) return steps;
      }
    }
    if (!progress) return steps;
  }
}

export interface SolveResult {
  /** Up to `limit` solutions found. */
  solutions: string[];
  /** The search finished (so `solutions` is all of them, if fewer than `limit`). */
  complete: boolean;
  nodes: number;
}

/** Count solutions (up to `limit`) by splitting and pruning with the trivial rules. */
export function solve(model: Model, start: Marks, limit = 2, deadline = Infinity): SolveResult {
  const res: SolveResult = { solutions: [], complete: true, nodes: 0 };
  const dfs = (m: Marks): boolean => {
    // Returns false to stop the search.
    res.nodes++;
    if ((res.nodes & 255) === 0 && performance.now() > deadline) {
      res.complete = false;
      return false;
    }
    if (findContra(model, m)) return true;
    const i = model.pickBranch(m);
    if (i === null) {
      const g = model.gridOf(m);
      if (g && checkSolved(model, m, g) && !res.solutions.includes(g)) res.solutions.push(g);
      return res.solutions.length < limit;
    }
    return dfs(setItem(model, m, i, true)) && dfs(setItem(model, m, i, false));
  };
  const finished = dfs(start);
  if (!finished && res.solutions.length >= limit) res.complete = true;
  return res;
}
