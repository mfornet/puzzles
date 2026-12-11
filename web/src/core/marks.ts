import type { Model } from './game';
import { OFF, ON, type Marks, type Rule } from './types';

/** `Rules.set i v`: mark `i` as `v`, and the items it forces. Returns a new array. */
export function setItem(model: Model, m: Marks, i: number, v: boolean): Marks {
  const n = m.slice();
  setInPlace(model, n, i, v);
  return n;
}

export function setInPlace(model: Model, n: Marks, i: number, v: boolean): void {
  for (const j of model.forcedOn(i, v)) n[j] |= ON;
  for (const j of model.forcedOff(i, v)) n[j] |= OFF;
  n[i] |= v ? ON : OFF;
}

/** The marks after setting every given, from no marks (`Rules.setAll givens (0, 0)`). */
export function startMarks(model: Model): Marks {
  const m = new Uint8Array(model.nItems);
  for (const [i, v] of model.givens) setInPlace(model, m, i, v);
  return m;
}

/** Item `i` is marked `v`: Lean's `Rules.Marked`. */
export function marked(m: Marks, i: number, v: boolean): boolean {
  return (m[i] & (v ? ON : OFF)) !== 0;
}

/** First item marked both on and off, or -1. */
export function overlapItem(m: Marks): number {
  for (let i = 0; i < m.length; i++) if (m[i] === 3) return i;
  return -1;
}

/** A contradiction in `m`: the generic `overlap`, else one of the game's rules. */
export function findContra(model: Model, m: Marks): Rule | null {
  const o = overlapItem(m);
  if (o >= 0) return { rule: 'overlap', args: model.coord(o) };
  return model.findRule(m);
}

/** Does the contradiction `r` hold in `m`? (Lean: `Contra.overlap` or the game's `check`.) */
export function checkContra(model: Model, m: Marks, r: Rule): boolean {
  if (r.rule === 'overlap') {
    const i = model.item(r.args);
    return i !== null && m[i] === 3;
  }
  return model.ruleShape(r) && model.checkRule(m, r);
}

export function describeContra(model: Model, r: Rule): string {
  if (r.rule === 'overlap') {
    const i = model.item(r.args);
    return i === null ? 'overlap' : `both ${model.label(i, true)} and ${model.label(i, false)}`;
  }
  return model.describeRule(r);
}

export function contraCells(model: Model, r: Rule): number[] {
  if (r.rule === 'overlap') {
    const i = model.item(r.args);
    return i === null ? [] : [model.cellOf(i)];
  }
  return model.ruleCells(r);
}

/** A `solved` leaf holds: `g` is valid and every item is marked as in `g` (`Solving.finish`). */
export function checkSolved(model: Model, m: Marks, g: string): boolean {
  if (!model.valid(g)) return false;
  for (let i = 0; i < model.nItems; i++) if (!marked(m, i, model.enc(g, i))) return false;
  return true;
}

/** Number of unmarked items. */
export function unknownCount(m: Marks): number {
  let k = 0;
  for (let i = 0; i < m.length; i++) if (m[i] === 0) k++;
  return k;
}
