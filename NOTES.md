Thoughts to implement in some order:

- We should run Solving.cells after almost any other tactic. For now we should do it after sudoku_start and after sudoku_lookahead
- sudoku_lookahead! should try to solve the first goal using suduku_contra right away
- We need a better way of stating the numbers, it is very akward to use 4 for 5

- Given an arbitrary sudoku we want to be able to prove anything about it (not just uniqueness), we should be able to prove multiple or empty. Solving right now will
  only allow proving uniqueness (fine for now).

- Can we generalize lookahead for every game (will be relevant when we add a new game). I guess the board we will only be able to do it if the Image is Bool.
