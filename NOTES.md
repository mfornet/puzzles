Thoughts to implement in some order:

- Implement the most basic strategy which is look-ahead, try one value: we claim ahead of time that this will lead to an empty state so we go and try to prove it,
  and at the end we use that as a proof that the value can't be in the final answer.

- We should run Solving.cells after almost any other tactic.

- Given an arbitrary sudoku we want to be able to prove anything about it (not just uniqueness), we should be able to prove multiple or empty. Solving right now will
  only allow proving uniqueness (fine for now).
