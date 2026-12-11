import { supportedClaim, verifyTree } from '../core/check';
import type { Model } from '../core/game';
import { checkContra, checkSolved, contraCells, describeContra, findContra } from '../core/marks';
import { Tree, type Op, type Stats } from '../core/tree';
import type { ClaimData, Marks, Rule } from '../core/types';
import { modelOf } from '../games';
import { forcedInWorker } from '../strategies/client';
import { settings } from './settings.svelte';
import { workspace, type Entry, type SavedLog } from './workspace.svelte';

export interface LogEntry extends SavedLog {
  /** Marks at the node when the op happened (for the step viewer). */
  marks?: Marks;
  item?: number;
  rule?: Rule;
}

interface Batch {
  id: number;
  ops: Op[];
  inverses: Op[];
  /** Log seqs of this batch. */
  seqs: number[];
}

/** A highlight on the board: cells of a rule, or one item. */
export interface Highlight {
  cells: number[];
  items: number[];
  tone: 'bad' | 'ok' | 'focus';
  text: string;
}

/**
 * The solve session of one workspace entry: the tree, the focused leaf, the log and undo/redo.
 * The tree is plain JS; `rev` bumps on every change so the UI re-derives what it shows.
 */
export class Session {
  readonly model: Model;
  readonly tree: Tree;
  rev = $state(0);
  focus = $state(0);
  log = $state.raw<LogEntry[]>([]);
  /** Batches currently undone (their log lines show struck through). */
  undone = $state.raw<Set<number>>(new Set());
  /** Index into `log` while stepping through history, else `null`. */
  viewing = $state<number | null>(null);
  busy = $state<string | null>(null);
  flash = $state<Highlight | null>(null);
  error = $state<string | null>(null);

  private undoStack: Batch[] = [];
  private redoStack: Batch[] = [];
  private batchSeq = 0;
  private logSeq = 0;
  private current: Batch | null = null;
  private pendingLog: LogEntry[] = [];
  private flashTimer: ReturnType<typeof setTimeout> | null = null;

  constructor(readonly entry: Entry) {
    this.model = modelOf(entry.puzzle);
    let tree = new Tree(this.model);
    if (entry.tree) {
      try {
        tree = Tree.fromJson(this.model, entry.tree);
      } catch (e) {
        this.error = `could not load the saved tree: ${String(e)}`;
      }
    }
    this.tree = tree;
    this.log = (entry.log ?? []).map((l) => ({ ...l }));
    this.logSeq = this.log.reduce((a, l) => Math.max(a, l.seq), 0);
    this.batchSeq = this.log.reduce((a, l) => Math.max(a, l.batch), 0);
    // Open work first; a finished proof opens on its (first) solution.
    this.focus =
      this.firstOpen() ?? tree.leaves().find((l) => tree.get(l).kind === 'solved') ?? tree.root;
    // A fresh tree: let the automatic strategies look at the root.
    if (!entry.tree) this.act('auto', () => this.autos([tree.root]));
  }

  /* ---------------- derived views ---------------- */

  get game() {
    return this.model.game;
  }

  private statsMemo: { rev: number; v: Stats } | null = null;
  stats(): Stats {
    const rev = this.rev;
    if (this.statsMemo?.rev !== rev) this.statsMemo = { rev, v: this.tree.stats() };
    return this.statsMemo.v;
  }

  claim(): ClaimData | null {
    const s = this.stats();
    if (s.open === 0 && s.solved === 0) return { kind: 'empty', grids: [] };
    if (s.open === 0 && s.solved === 1) return { kind: 'unique', grids: [s.grids[0]] };
    if (s.solved >= 2) return { kind: 'multiple', grids: [s.grids[0], s.grids[1]] };
    return null;
  }

  focusMarks(): Marks {
    void this.rev;
    return this.tree.marksAt(this.tree.has(this.focus) ? this.focus : this.tree.root);
  }

  focusNode() {
    void this.rev;
    return this.tree.get(this.tree.has(this.focus) ? this.focus : this.tree.root);
  }

  /** What the board shows: the focus, or a log step being viewed. */
  view(): { marks: Marks; hl: Highlight | null; live: boolean } {
    void this.rev;
    if (this.viewing !== null) {
      const l = this.log[this.viewing];
      if (l) {
        const marks = l.marks ?? (this.tree.has(l.node) ? this.tree.marksAt(l.node) : this.focusMarks());
        const hl: Highlight = {
          cells: l.rule ? contraCells(this.model, l.rule) : [],
          items: l.item !== undefined ? [l.item] : [],
          tone: l.kind === 'close' ? 'bad' : l.kind === 'solve' ? 'ok' : 'focus',
          text: l.text,
        };
        return { marks, hl, live: false };
      }
    }
    const n = this.focusNode();
    let hl: Highlight | null = this.flash;
    if (!hl && n.kind === 'contra')
      hl = { cells: contraCells(this.model, n.rule!), items: [], tone: 'bad', text: describeContra(this.model, n.rule!) };
    return { marks: this.focusMarks(), hl, live: true };
  }

  firstOpen(): number | null {
    return this.tree.openLeaves()[0] ?? null;
  }

  /** The next open leaf after `id` in tree order, wrapping around. */
  nextOpenAfter(id: number, dir = 1): number | null {
    const leaves = this.tree.leaves();
    const open = new Set(leaves.filter((l) => this.tree.get(l).kind === 'open'));
    if (!open.size) return null;
    let at = leaves.indexOf(id);
    if (at < 0) {
      // `id` is not a leaf (or gone): start from the first leaf under it.
      at = this.tree.has(id) ? leaves.indexOf(this.tree.leaves(id)[0]) - dir : -1;
    }
    for (let k = 1; k <= leaves.length; k++) {
      const j = leaves[(((at + dir * k) % leaves.length) + leaves.length) % leaves.length];
      if (open.has(j)) return j;
    }
    return null;
  }

  /** Solved leaves, in tree order. */
  solvedLeaves(): number[] {
    void this.rev;
    return this.tree.leaves().filter((id) => this.tree.get(id).kind === 'solved');
  }

  /* ---------------- batches, log, undo ---------------- */

  private act(by: string, f: () => void) {
    const b: Batch = { id: ++this.batchSeq, ops: [], inverses: [], seqs: [] };
    this.current = b;
    try {
      f();
    } finally {
      this.current = null;
      if (this.pendingLog.length) this.log = [...this.log, ...this.pendingLog];
      this.pendingLog = [];
    }
    if (b.ops.length) {
      this.undoStack.push(b);
      // A new change drops redo history; its log lines go.
      if (this.redoStack.length) {
        const gone = new Set(this.redoStack.flatMap((r) => r.seqs));
        this.log = this.log.filter((l) => !gone.has(l.seq));
        this.redoStack = [];
        this.undone = new Set();
      }
    }
    this.viewing = null;
    this.changed();
    void by;
  }

  private op(op: Op, text: string, extra: Partial<LogEntry> = {}) {
    const b = this.current!;
    const marks = this.tree.marksAt(op.node);
    const inv = this.tree.apply(op);
    b.ops.push(op);
    b.inverses.push(inv);
    const seq = ++this.logSeq;
    b.seqs.push(seq);
    this.pendingLog.push({ seq, batch: b.id, by: 'by' in op ? op.by : 'user', text, node: op.node, kind: op.t, marks, ...extra });
  }

  private changed() {
    this.rev++;
    this.saveSoon();
  }

  private saveTimer: ReturnType<typeof setTimeout> | null = null;
  /** Saving serializes the whole tree: do it once things are quiet, not on every click. */
  private saveSoon() {
    if (this.saveTimer) clearTimeout(this.saveTimer);
    this.saveTimer = setTimeout(() => this.save(), 400);
  }

  /** Save now (also called when leaving the view). */
  flush() {
    if (this.saveTimer) {
      clearTimeout(this.saveTimer);
      this.save();
      workspace.saveNow();
    }
  }

  private save() {
    this.saveTimer = null;
    const s = this.tree.stats();
    const c = supportedClaimFromStats(s);
    workspace.update(this.entry.id, {
      tree: this.tree.toJson(),
      status: c ? c.kind : 'progress',
      locked: true,
      log: this.log.slice(-2000).map(({ seq, batch, by, text, node, kind }) => ({ seq, batch, by, text, node, kind })),
    });
  }

  canUndo() {
    void this.rev;
    return this.undoStack.length > 0;
  }
  canRedo() {
    void this.rev;
    return this.redoStack.length > 0;
  }

  undo() {
    const b = this.undoStack.pop();
    if (!b) return;
    for (let k = b.inverses.length - 1; k >= 0; k--) this.tree.apply(b.inverses[k]);
    this.redoStack.push(b);
    this.undone = new Set(this.undone).add(b.id);
    this.refocus();
    this.viewing = null;
    this.changed();
  }

  redo() {
    const b = this.redoStack.pop();
    if (!b) return;
    b.inverses = b.ops.map((o) => this.tree.apply(o));
    this.undoStack.push(b);
    const u = new Set(this.undone);
    u.delete(b.id);
    this.undone = u;
    this.refocus();
    this.viewing = null;
    this.changed();
  }

  private refocus() {
    if (!this.tree.has(this.focus) || this.tree.get(this.focus).kind === 'split')
      this.focus = this.nextOpenAfter(this.focus) ?? this.tree.root;
  }

  /* ---------------- strategies ---------------- */

  private mode(id: string) {
    return settings.mode(this.game, id);
  }

  /** Run the automatic strategies on these leaves (inside the current batch). */
  private autos(leaves: number[]) {
    for (const id of leaves) {
      if (!this.tree.has(id) || this.tree.get(id).kind !== 'open') continue;
      if (this.mode('auto-close') === 'auto') this.tryClose(id, 'auto-close');
      if (this.tree.get(id).kind === 'open' && this.mode('auto-finish') === 'auto') this.tryFinish(id, 'auto-finish');
    }
  }

  private tryClose(id: number, by: string): boolean {
    const r = findContra(this.model, this.tree.marksAt(id));
    if (!r) return false;
    this.op({ t: 'close', node: id, rule: r, by }, `✗ ${this.branchName(id)} · ${describeContra(this.model, r)}`, { rule: r });
    return true;
  }

  private tryFinish(id: number, by: string): boolean {
    const m = this.tree.marksAt(id);
    const g = this.model.gridOf(m);
    if (!g || !checkSolved(this.model, m, g)) return false;
    this.op({ t: 'solve', node: id, grid: g, by }, `✓ solved at ${this.branchName(id)}`);
    return true;
  }

  /** `b3=4` for the branch that leads to `id`. */
  branchName(id: number): string {
    const n = this.tree.get(id);
    if (n.parent < 0) return 'start';
    return this.model.label(this.tree.get(n.parent).item!, n.value!);
  }

  /** Button: run strategy `id` on the focused leaf (or every open leaf for closing). */
  runButton(id: string) {
    if (id === 'forced-moves') return void this.forced();
    this.act(id, () => {
      const leaves = id === 'auto-close' ? this.tree.openLeaves() : [this.focus];
      for (const l of leaves) {
        if (!this.tree.has(l) || this.tree.get(l).kind !== 'open') continue;
        if (id === 'auto-close') this.tryClose(l, id);
        else this.tryFinish(l, id);
      }
    });
    this.refocus();
  }

  /** Forced moves on the focused leaf, computed in the worker. */
  async forced() {
    const leaf = this.focus;
    if (!this.tree.has(leaf) || this.tree.get(leaf).kind !== 'open' || this.busy) return;
    const rev = this.rev;
    this.busy = 'forced moves…';
    try {
      const steps = await forcedInWorker(this.entry.puzzle, this.tree.marksAt(leaf));
      if (this.rev !== rev || !steps.length) return;
      let id = leaf;
      this.act('forced-moves', () => {
        for (const s of steps) {
          const by = 'forced-moves';
          this.op({ t: 'split', node: id, item: s.item, by }, `split ${this.model.label(s.item, true)}`, { item: s.item });
          const n = this.tree.get(id);
          const [keep, dead] = s.value ? [n.on!, n.off!] : [n.off!, n.on!];
          if (!checkContra(this.model, this.tree.marksAt(dead), s.rule)) throw new Error('forced moves: bad step');
          this.op(
            { t: 'close', node: dead, rule: s.rule, by },
            `✗ ${this.branchName(dead)} · ${describeContra(this.model, s.rule)}`,
            { rule: s.rule, item: s.item },
          );
          id = keep;
        }
        this.autos([id]);
      });
      this.focus = this.tree.get(id).kind === 'open' ? id : (this.nextOpenAfter(id) ?? id);
      this.flashText({ cells: [], items: steps.map((s) => s.item), tone: 'focus', text: `forced moves: ${steps.length} steps` });
    } catch (e) {
      this.error = String(e);
    } finally {
      this.busy = null;
    }
  }

  /* ---------------- user actions ---------------- */

  /** Split the focused leaf on `item`; then look at the branch `prefer` if it stays open. */
  split(item: number, prefer: boolean) {
    const id = this.focus;
    if (!this.tree.has(id) || this.tree.get(id).kind !== 'open') return;
    if (this.tree.marksAt(id)[item] !== 0) return;
    let closed: Rule | null = null;
    this.act('user', () => {
      this.op({ t: 'split', node: id, item, by: 'user' }, `split ${this.model.label(item, true)}`, { item });
      const n = this.tree.get(id);
      this.autos([n.on!, n.off!]);
      const other = this.tree.get(prefer ? n.off! : n.on!);
      if (other.kind === 'contra') closed = other.rule!;
    });
    const n = this.tree.get(id);
    const [want, other] = prefer ? [n.on!, n.off!] : [n.off!, n.on!];
    const wantNode = this.tree.get(want);
    if (wantNode.kind === 'open') this.focus = want;
    else if (this.tree.get(other).kind === 'open') this.focus = other;
    else this.focus = this.nextOpenAfter(want) ?? want;
    // Show why a branch closed.
    const shut = wantNode.kind === 'contra' ? wantNode.rule! : closed;
    if (shut)
      this.flashText({
        cells: contraCells(this.model, shut),
        items: [item],
        tone: 'bad',
        text: describeContra(this.model, shut),
      });
    else if (wantNode.kind === 'solved') this.flashText({ cells: [], items: [], tone: 'ok', text: 'solved' });
    if (this.mode('forced-moves') === 'auto') void this.forced();
  }

  /** Prune: turn the subtree at `node` back into an open leaf and look at it. */
  prune(node: number) {
    if (!this.tree.has(node) || this.tree.get(node).kind === 'open') return;
    this.act('user', () => {
      this.op({ t: 'prune', node, by: 'user' }, `prune at ${this.branchName(node)}`);
    });
    this.focus = node;
  }

  goto(id: number) {
    if (!this.tree.has(id)) return;
    this.viewing = null;
    this.focus = id;
  }

  nextOpen(dir = 1) {
    const n = this.nextOpenAfter(this.focus, dir);
    if (n !== null) this.goto(n);
  }

  /** Step through the log: `k` is an index, clamped; `null` returns to the live board. */
  viewStep(k: number | null) {
    if (k === null || !this.log.length) this.viewing = null;
    else this.viewing = Math.max(0, Math.min(this.log.length - 1, k));
  }

  private flashText(h: Highlight) {
    this.flash = h;
    if (this.flashTimer) clearTimeout(this.flashTimer);
    this.flashTimer = setTimeout(() => (this.flash = null), 1600);
  }

  /** Re-check the whole tree the way Lean will. */
  verify() {
    return verifyTree(this.model, this.tree.toJson());
  }

  finalClaim(): ClaimData | null {
    return supportedClaim(this.verify());
  }
}

function supportedClaimFromStats(s: Stats): ClaimData | null {
  if (s.open === 0 && s.solved === 0) return { kind: 'empty', grids: [] };
  if (s.open === 0 && s.solved === 1) return { kind: 'unique', grids: [s.grids[0]] };
  if (s.solved >= 2) return { kind: 'multiple', grids: [s.grids[0], s.grids[1]] };
  return null;
}
