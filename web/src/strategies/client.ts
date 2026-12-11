import type { PuzzleData } from '../core/types';
import type { ForcedStep, SolveResult } from './engine';
import type { WorkerRequest } from './worker';

type Pending = { resolve: (v: any) => void; reject: (e: Error) => void };

function spawn() {
  return new Worker(new URL('./worker.ts', import.meta.url), { type: 'module' });
}

class Channel {
  private w: Worker | null = null;
  private seq = 0;
  private pending = new Map<number, Pending>();

  private get worker(): Worker {
    if (!this.w) {
      this.w = spawn();
      this.w.onmessage = (e) => {
        const p = this.pending.get(e.data.id);
        if (!p) return;
        this.pending.delete(e.data.id);
        if (e.data.error) p.reject(new Error(e.data.error));
        else p.resolve(e.data.steps ?? e.data.result);
      };
    }
    return this.w;
  }

  call<T>(req: WorkerRequest extends infer R ? (R extends { id: number } ? Omit<R, 'id'> : never) : never): Promise<T> {
    const id = ++this.seq;
    return new Promise<T>((resolve, reject) => {
      this.pending.set(id, { resolve, reject });
      this.worker.postMessage({ ...req, id });
    });
  }

  /** Stop whatever is running (the worker is restarted on the next call). */
  cancel(): void {
    this.w?.terminate();
    this.w = null;
    for (const p of this.pending.values()) p.reject(new Error('cancelled'));
    this.pending.clear();
  }
}

const strategies = new Channel();
const solver = new Channel();

export const forcedInWorker = (puzzle: PuzzleData, marks: Uint8Array) =>
  strategies.call<ForcedStep[]>({ kind: 'forced', puzzle: $plain(puzzle), marks });

export function solveInWorker(puzzle: PuzzleData, ms = 4000): Promise<SolveResult & { ms: number }> {
  solver.cancel();
  return solver.call({ kind: 'solve', puzzle: $plain(puzzle), ms });
}

export const cancelSolve = () => solver.cancel();

/** A structured-cloneable copy (Svelte state proxies cannot be posted). */
function $plain(p: PuzzleData): PuzzleData {
  return { game: p.game, rows: p.rows, cols: p.cols, spec: p.spec, meta: { ...p.meta } };
}
