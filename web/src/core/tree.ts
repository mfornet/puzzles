import type { Model } from './game';
import { setItem, startMarks } from './marks';
import type { ClaimData, JsonNode, Marks, Rule } from './types';

export type NodeKind = 'open' | 'split' | 'contra' | 'solved';

export interface TNode {
  id: number;
  /** Parent split, or -1 for the root. */
  parent: number;
  /** The value of the parent's item on this branch (`true`: the item is on). */
  value: boolean | null;
  by: string;
  kind: NodeKind;
  item?: number;
  on?: number;
  off?: number;
  rule?: Rule;
  grid?: string;
}

/** A detached copy of a subtree, used to undo a prune. */
export interface Snapshot {
  nodes: TNode[];
}

/** One atomic change to the tree. */
export type Op =
  /** `ids`: the children's ids, filled in when first applied so that redo reuses them. */
  | { t: 'split'; node: number; item: number; by: string; ids?: [number, number] }
  | { t: 'close'; node: number; rule: Rule; by: string }
  | { t: 'solve'; node: number; grid: string; by: string }
  | { t: 'prune'; node: number; by: string }
  // Inverses, used by undo.
  | { t: 'unsplit'; node: number }
  | { t: 'reopen'; node: number; by: string }
  | { t: 'restore'; node: number; snap: Snapshot };

export interface Stats {
  open: number;
  contra: number;
  solved: number;
  splits: number;
  /** Grids of the solved leaves, in tree order. */
  grids: string[];
}

/**
 * The proof tree, mutable, with stable node ids. The marks at a node depend only on its path,
 * which never changes while the node exists, so they are cached by id.
 */
export class Tree {
  readonly nodes = new Map<number, TNode>();
  readonly root: number;
  private nextId = 0;
  private cache = new Map<number, Marks>();

  constructor(readonly model: Model) {
    this.root = this.add(-1, null, 'user');
  }

  private add(parent: number, value: boolean | null, by: string, want?: number): number {
    const id = want ?? this.nextId++;
    if (want !== undefined) this.nextId = Math.max(this.nextId, want + 1);
    this.nodes.set(id, { id, parent, value, by, kind: 'open' });
    return id;
  }

  get(id: number): TNode {
    const n = this.nodes.get(id);
    if (!n) throw new Error(`no node ${id}`);
    return n;
  }

  has(id: number): boolean {
    return this.nodes.has(id);
  }

  /** The marks at node `id`: the givens, then every split on the way down. */
  marksAt(id: number): Marks {
    const hit = this.cache.get(id);
    if (hit) return hit;
    const n = this.get(id);
    let m: Marks;
    if (n.parent < 0) m = startMarks(this.model);
    else {
      const p = this.get(n.parent);
      m = setItem(this.model, this.marksAt(p.id), p.item!, n.value!);
    }
    this.cache.set(id, m);
    return m;
  }

  /** Apply an op; returns its inverse. Throws if it does not apply. */
  apply(op: Op): Op {
    const n = this.get(op.node);
    switch (op.t) {
      case 'split': {
        if (n.kind !== 'open') throw new Error('split: node is not open');
        n.kind = 'split';
        n.item = op.item;
        n.by = op.by;
        n.on = this.add(n.id, true, op.by, op.ids?.[0]);
        n.off = this.add(n.id, false, op.by, op.ids?.[1]);
        op.ids = [n.on, n.off];
        return { t: 'unsplit', node: n.id };
      }
      case 'close':
      case 'solve': {
        if (n.kind !== 'open') throw new Error(`${op.t}: node is not open`);
        const prevBy = n.by;
        n.by = op.by;
        if (op.t === 'close') {
          n.kind = 'contra';
          n.rule = op.rule;
        } else {
          n.kind = 'solved';
          n.grid = op.grid;
        }
        return { t: 'reopen', node: n.id, by: prevBy };
      }
      case 'prune': {
        if (n.kind === 'open') throw new Error('prune: node is already open');
        const snap = this.snapshot(n.id);
        this.clear(n);
        return { t: 'restore', node: n.id, snap };
      }
      case 'unsplit': {
        if (n.kind !== 'split') throw new Error('unsplit: not a split');
        const item = n.item!;
        const ids: [number, number] = [n.on!, n.off!];
        this.clear(n);
        return { t: 'split', node: n.id, item, by: n.by, ids };
      }
      case 'reopen': {
        const inv: Op =
          n.kind === 'contra'
            ? { t: 'close', node: n.id, rule: n.rule!, by: n.by }
            : { t: 'solve', node: n.id, grid: n.grid!, by: n.by };
        n.kind = 'open';
        n.by = op.by;
        delete n.rule;
        delete n.grid;
        return inv;
      }
      case 'restore': {
        for (const s of op.snap.nodes) this.nodes.set(s.id, { ...s });
        return { t: 'prune', node: n.id, by: n.by };
      }
    }
  }

  /** Turn `n` back into an open leaf, deleting its descendants. */
  private clear(n: TNode): void {
    if (n.kind === 'split') {
      for (const c of [n.on!, n.off!]) this.remove(c);
    }
    n.kind = 'open';
    delete n.item;
    delete n.on;
    delete n.off;
    delete n.rule;
    delete n.grid;
  }

  private remove(id: number): void {
    const n = this.get(id);
    if (n.kind === 'split') {
      this.remove(n.on!);
      this.remove(n.off!);
    }
    this.nodes.delete(id);
    this.cache.delete(id);
  }

  private snapshot(id: number): Snapshot {
    const out: TNode[] = [];
    const walk = (i: number) => {
      const n = this.get(i);
      out.push({ ...n });
      if (n.kind === 'split') {
        walk(n.on!);
        walk(n.off!);
      }
    };
    walk(id);
    return { nodes: out };
  }

  /** Leaves in tree order (`on` before `off`). */
  leaves(from = this.root): number[] {
    const out: number[] = [];
    const stack = [from];
    while (stack.length) {
      const n = this.get(stack.pop()!);
      if (n.kind === 'split') stack.push(n.off!, n.on!);
      else out.push(n.id);
    }
    return out;
  }

  openLeaves(): number[] {
    return this.leaves().filter((id) => this.get(id).kind === 'open');
  }

  /** The splits from the root down to `id`, with the branch taken. */
  path(id: number): { node: number; item: number; value: boolean }[] {
    const out: { node: number; item: number; value: boolean }[] = [];
    let n = this.get(id);
    while (n.parent >= 0) {
      const p = this.get(n.parent);
      out.push({ node: p.id, item: p.item!, value: n.value! });
      n = p;
    }
    return out.reverse();
  }

  depth(id: number): number {
    let d = 0;
    let n = this.get(id);
    while (n.parent >= 0) {
      d++;
      n = this.get(n.parent);
    }
    return d;
  }

  stats(): Stats {
    const s: Stats = { open: 0, contra: 0, solved: 0, splits: 0, grids: [] };
    const stack = [this.root];
    while (stack.length) {
      const n = this.get(stack.pop()!);
      if (n.kind === 'split') {
        s.splits++;
        stack.push(n.off!, n.on!);
      } else if (n.kind === 'open') s.open++;
      else if (n.kind === 'contra') s.contra++;
      else {
        s.solved++;
        s.grids.push(n.grid!);
      }
    }
    return s;
  }

  toJson(id = this.root): JsonNode {
    const n = this.get(id);
    const by = n.by;
    switch (n.kind) {
      case 'open':
        return { open: true, by };
      case 'contra':
        return { contra: n.rule!, by };
      case 'solved':
        return { solved: n.grid!, by };
      case 'split':
        return {
          split: this.model.coord(n.item!),
          on: this.toJson(n.on!),
          off: this.toJson(n.off!),
          by,
        };
    }
  }

  /** Build a tree from JSON. Checks the shape only; use `verifyTree` for the logic. */
  static fromJson(model: Model, json: JsonNode): Tree {
    const t = new Tree(model);
    const build = (id: number, j: JsonNode, path: string) => {
      if (typeof j !== 'object' || j === null) throw new Error(`${path}: not a node`);
      const by = typeof j.by === 'string' ? j.by : 'user';
      if ('split' in j) {
        const item = Array.isArray(j.split) ? model.item(j.split) : null;
        if (item === null) throw new Error(`${path}: bad item ${JSON.stringify(j.split)}`);
        t.apply({ t: 'split', node: id, item, by });
        const n = t.get(id);
        build(n.on!, j.on, `${path}.on`);
        build(n.off!, j.off, `${path}.off`);
      } else if ('contra' in j) {
        const r = j.contra;
        if (!r || typeof r.rule !== 'string' || !Array.isArray(r.args) || !r.args.every(Number.isInteger))
          throw new Error(`${path}: bad rule`);
        t.apply({ t: 'close', node: id, rule: { rule: r.rule, args: [...r.args] }, by });
      } else if ('solved' in j) {
        if (typeof j.solved !== 'string') throw new Error(`${path}: bad grid`);
        t.apply({ t: 'solve', node: id, grid: j.solved, by });
      } else if ('open' in j) {
        t.get(id).by = by;
      } else throw new Error(`${path}: unknown node`);
    };
    build(t.root, json, 'tree');
    return t;
  }
}

/** The claim a tree proves, if any (every leaf assumed checked). */
export function claimOf(s: Stats): ClaimData | null {
  if (s.open === 0 && s.solved === 0) return { kind: 'empty', grids: [] };
  if (s.open === 0 && s.solved === 1) return { kind: 'unique', grids: [s.grids[0]] };
  if (s.solved >= 2) return { kind: 'multiple', grids: [s.grids[0], s.grids[1]] };
  return null;
}
