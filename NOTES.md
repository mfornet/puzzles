Thoughts to implement in some order:

## Sudoku and quality of live

- We need a better way of stating the numbers, it is very akward to use 4 for 5

- In the middle of a solution, I don't like sudoku_finish being marked with red squiggles, I'd like it to behave similar to sorry, or just use sorry instead, and check check_answer be the one that complains.

- Given an arbitrary sudoku we want to be able to prove anything about it (not just uniqueness), we should be able to prove multiple or empty. Solving right now will
  only allow proving uniqueness (fine for now).

## Other puzzles

- Implement some of the puzzles from this page: https://www.puzzle-loop.com/
- Implement Murdoku

- ~~Can we generalize lookahead for every game~~ Done in `Puzzles/Lookahead/`: a game gives its boolean form (`Lookahead.Rules`) and a `Lookahead.Tactic.Game`, then `register_lookahead_game`. Used by Sudoku (items `(cell, digit)`) and Binairo+ (items = cells).

## Long term

- Create a web version of this project where we can generate and check lean solutions for puzzles, this should involve users bringing their own puzzles, and writing solutions that might involve uniqueness, empty, multiple.
