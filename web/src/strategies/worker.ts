/// <reference lib="webworker" />
import { startMarks } from '../core/marks';
import type { PuzzleData } from '../core/types';
import { modelOf } from '../games';
import { forcedSteps, solve } from './engine';

export type WorkerRequest =
  | { id: number; kind: 'forced'; puzzle: PuzzleData; marks: Uint8Array }
  | { id: number; kind: 'solve'; puzzle: PuzzleData; ms: number };

self.onmessage = (e: MessageEvent<WorkerRequest>) => {
  const req = e.data;
  try {
    const model = modelOf(req.puzzle);
    if (req.kind === 'forced') {
      const steps = forcedSteps(model, req.marks, { deadline: performance.now() + 5000 });
      postMessage({ id: req.id, steps });
    } else {
      const t0 = performance.now();
      const res = solve(model, startMarks(model), 2, t0 + req.ms);
      postMessage({ id: req.id, result: { ...res, ms: performance.now() - t0 } });
    }
  } catch (err) {
    postMessage({ id: req.id, error: String(err) });
  }
};
