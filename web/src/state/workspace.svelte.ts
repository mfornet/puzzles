import type { ClaimKind, JsonNode, PuzzleData } from '../core/types';

/** A log line as saved locally (the marks snapshot is not saved). */
export interface SavedLog {
  seq: number;
  batch: number;
  by: string;
  text: string;
  node: number;
  kind: string;
}

/** One puzzle in the local workspace, with its proof work. */
export interface Entry {
  id: string;
  puzzle: PuzzleData;
  /** The proof tree (draft or final). */
  tree?: JsonNode;
  /** Locked puzzles cannot be edited: their proof has started. */
  locked: boolean;
  /** Set for puzzles from the repo's catalog. */
  catalogId?: string;
  /** What the tree proves so far. */
  status?: ClaimKind | 'progress';
  log?: SavedLog[];
  created: number;
  updated: number;
}

const KEY = 'lp:entries:v1';

function load(): Entry[] {
  try {
    const x = JSON.parse(localStorage.getItem(KEY) ?? '[]');
    return Array.isArray(x) ? x : [];
  } catch {
    return [];
  }
}

export const newId = () => Math.random().toString(36).slice(2, 10);

class Workspace {
  /** Immutable entries (replaced on change): trees can be large, so they are not deep proxies. */
  entries = $state.raw<Entry[]>(load());
  private timer: ReturnType<typeof setTimeout> | null = null;
  /** Set when the browser refused to save (storage full). */
  saveError = $state<string | null>(null);

  get(id: string): Entry | undefined {
    return this.entries.find((e) => e.id === id);
  }

  add(e: Omit<Entry, 'id' | 'created' | 'updated'>): Entry {
    const now = Date.now();
    const entry: Entry = { ...e, id: newId(), created: now, updated: now };
    this.entries = [entry, ...this.entries];
    this.saveSoon();
    return entry;
  }

  update(id: string, patch: Partial<Entry>) {
    this.entries = this.entries.map((e) => (e.id === id ? { ...e, ...patch, updated: Date.now() } : e));
    this.saveSoon();
  }

  remove(id: string) {
    this.entries = this.entries.filter((e) => e.id !== id);
    this.saveSoon();
  }

  /** The entry of a catalog challenge, created on first use. */
  forCatalog(catalogId: string, puzzle: PuzzleData): Entry {
    return (
      this.entries.find((e) => e.catalogId === catalogId) ??
      this.add({ puzzle, locked: true, catalogId })
    );
  }

  saveSoon() {
    if (this.timer) clearTimeout(this.timer);
    this.timer = setTimeout(() => this.saveNow(), 250);
  }

  saveNow() {
    this.timer = null;
    try {
      localStorage.setItem(KEY, JSON.stringify(this.entries));
      this.saveError = null;
    } catch (err) {
      this.saveError = String(err);
    }
  }
}

export const workspace = new Workspace();
addEventListener('beforeunload', () => workspace.saveNow());
