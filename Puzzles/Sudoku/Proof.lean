module
public import Puzzles.Sudoku.Solving
public import Puzzles.Proof.Tree

/-!
# Sudoku proof trees

The sudoku half of checking proofs made in the web app (`Puzzles.Proof.Tree`). An item is
`((r, x), d)` with bit `(r * 9 + x) * 9 + d` (`Sudoku.bit`; digits `0`–`8` here, `1`–`9` in
the JSON). The contradiction rules are those of `Puzzles.Sudoku.Solving`:

| JSON                              | `Rule`         | lemma                 |
|-----------------------------------|----------------|-----------------------|
| `noDigit [r, x]`                  | `noDigit`      | `Contra.no_digit`     |
| `rowMissing [r, d]`               | `rowMissing`   | `Contra.row_missing`  |
| `colMissing [x, d]`               | `colMissing`   | `Contra.col_missing`  |
| `boxMissing [b, d]`               | `boxMissing`   | `Contra.box_missing`  |
| `peersClash [r₁, x₁, r₂, x₂, d]`  | `peersClash`   | `Contra.peers_clash`  |

`unique`, `none` and `multiple` prove the claims, with every hypothesis an equation that the
kernel checks by evaluation (the proof terms use `Eq.refl`). `#check_proof` builds them.
-/

@[expose] public section

namespace Sudoku.Proof

open Lookahead
open _root_.Proof (Tree solvedAt empty_sound unique_sound multiple_sound)

/-- A sudoku contradiction rule, with 0-based rows, columns, boxes and digits. -/
inductive Rule where
  | noDigit (r x : Nat)
  | rowMissing (r d : Nat)
  | colMissing (x d : Nat)
  | boxMissing (b d : Nat)
  | peersClash (r₁ x₁ r₂ x₂ d : Nat)
  deriving Inhabited, Repr

/-- The item with bit `n`. -/
def item (n : Nat) : Option (Cell × Digit) :=
  if h : n < 729 then some ((⟨n / 81, by omega⟩, ⟨n / 9 % 9, by omega⟩), ⟨n % 9, by omega⟩)
  else none

/-- Do the marks break rule `r`? -/
def Rule.check (on off : Nat) : Rule → Bool
  | .noDigit r x =>
    if h : r < 9 ∧ x < 9 then
      (List.finRange 9).all fun d => off.testBit (bit ((⟨r, h.1⟩, ⟨x, h.2⟩), d))
    else false
  | .rowMissing r d =>
    if h : r < 9 ∧ d < 9 then
      (List.finRange 9).all fun x => off.testBit (bit ((⟨r, h.1⟩, x), ⟨d, h.2⟩))
    else false
  | .colMissing x d =>
    if h : x < 9 ∧ d < 9 then
      (List.finRange 9).all fun r => off.testBit (bit ((r, ⟨x, h.1⟩), ⟨d, h.2⟩))
    else false
  | .boxMissing b d =>
    if h : b < 9 ∧ d < 9 then
      (List.finRange 9).all fun j => off.testBit (bit (boxCell ⟨b, h.1⟩ j, ⟨d, h.2⟩))
    else false
  | .peersClash r₁ x₁ r₂ x₂ d =>
    if h : r₁ < 9 ∧ x₁ < 9 ∧ r₂ < 9 ∧ x₂ < 9 ∧ d < 9 then
      decide (Peers (⟨r₁, h.1⟩, ⟨x₁, h.2.1⟩) (⟨r₂, h.2.2.1⟩, ⟨x₂, h.2.2.2.1⟩)) &&
      on.testBit (bit ((⟨r₁, h.1⟩, ⟨x₁, h.2.1⟩), ⟨d, h.2.2.2.2⟩)) &&
      on.testBit (bit ((⟨r₂, h.2.2.1⟩, ⟨x₂, h.2.2.2.1⟩), ⟨d, h.2.2.2.2⟩))
    else false

theorem Rule.check_sound {c : Clues} (r : Rule) (on off : Nat) (h : r.check on off = true) :
    Contra (rules c) on off := by
  cases r with
  | noDigit r x =>
    simp only [Rule.check] at h
    split at h
    · exact Sudoku.Contra.no_digit _ fun d => List.all_eq_true.mp h d (List.mem_finRange d)
    · cases h
  | rowMissing r d =>
    simp only [Rule.check] at h
    split at h
    · exact Sudoku.Contra.row_missing _ _ fun x => List.all_eq_true.mp h x (List.mem_finRange x)
    · cases h
  | colMissing x d =>
    simp only [Rule.check] at h
    split at h
    · exact Sudoku.Contra.col_missing _ _ fun r => List.all_eq_true.mp h r (List.mem_finRange r)
    · cases h
  | boxMissing b d =>
    simp only [Rule.check] at h
    split at h
    · rename_i hbd
      refine Sudoku.Contra.box_missing ⟨b, hbd.1⟩ ⟨d, hbd.2⟩ fun k hk => ?_
      obtain ⟨j, hj⟩ := exists_boxCell k
      rw [hk] at hj
      have := List.all_eq_true.mp h j (List.mem_finRange j)
      rwa [hj] at this
    · cases h
  | peersClash r₁ x₁ r₂ x₂ d =>
    simp only [Rule.check] at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact Sudoku.Contra.peers_clash _ _ _ h.1.1 h.1.2 h.2
    · cases h

/-- Checking sudoku proof trees for the clues `c`. -/
def checker (c : Clues) : _root_.Proof.Checker (rules c) Rule where
  item := item
  rule r on off := r.check on off
  rule_sound r on off h := r.check_sound on off h

/-! ### Grids packed in numbers -/

/-- `gridOfNat n` is a solution of `Clues.ofNat nc`, checked on bitmasks (as `finish_fast`):
it keeps the clues, and no item of the grid rules out another one. `on` is the bitmask of the
grid's items. -/
def validBits (nc n on : Nat) : Bool :=
  ((List.finRange 9).all fun r => (List.finRange 9).all fun x =>
    (Clues.ofNat nc (r, x)).all fun v => decide (gridOfNat n (r, x) = v)) &&
  (gridItems (gridOfNat n)).all fun i => on &&& (relatedMask i ^^^ 2 ^ bit i) == 0

theorem valid_of_bits {nc n on : Nat} (hon : on = mask (gridItems (gridOfNat n)))
    (h : validBits nc n on = true) : Valid (Clues.ofNat nc) (gridOfNat n) := by
  simp only [validBits, Bool.and_eq_true] at h
  refine ⟨fun ⟨r, x⟩ v hv => ?_, peers_of_bits hon h.2⟩
  have := List.all_eq_true.mp (List.all_eq_true.mp h.1 r (List.mem_finRange r)) x
    (List.mem_finRange x)
  simpa [hv] using this

/-- Two grids differ in some cell. -/
def differ (n₁ n₂ : Nat) : Bool :=
  allCells.any fun k => gridOfNat n₁ k != gridOfNat n₂ k

theorem ne_of_differ {n₁ n₂ : Nat} (h : differ n₁ n₂ = true) : gridOfNat n₁ ≠ gridOfNat n₂ := by
  intro he
  obtain ⟨k, -, hk⟩ := List.any_eq_true.mp h
  simp [he] at hk

/-! ### The claims

Each takes the clues `c` with `hcn : c = Clues.ofNat nc` (from `Clues.ofString_list`), and each
grid `grid s` with its characters `l` and number `n` (as `finish_fast`). -/

theorem grid_eq_ofNat (s : String) (l : List Char) (hs : s = String.ofList l) (n : Nat)
    (hn : n = Clues.listNat l) : grid s = gridOfNat n :=
  grid_eq s n (by rw [hs, String.toList_ofList]; exact hn)

/-- No solution: a tree with no `solved` leaf. -/
theorem none (c : Clues) (nc : Nat) (hcn : c = Clues.ofNat nc) (t : Tree Rule)
    (h : t.check (checker (Clues.ofNat nc)) (fun _ _ => false) (_root_.Proof.start (rules (Clues.ofNat nc)))
      = true) :
    (Claim.none : Claim (puzzle c)).Holds := by
  subst hcn
  exact empty_sound (P := puzzle _) (enc := oneHotGrid) _ (fun _ hf => satisfies_of_valid hf) t h

/-- `grid s` is the only solution: a tree whose `solved` leaves are that grid. -/
theorem unique (c : Clues) (nc : Nat) (hcn : c = Clues.ofNat nc)
    (s : String) (l : List Char) (hs : s = String.ofList l) (n : Nat) (hn : n = Clues.listNat l)
    (on : Nat) (hon : on = mask (gridItems (gridOfNat n))) (hv : validBits nc n on = true)
    (t : Tree Rule)
    (h : t.check (checker (Clues.ofNat nc))
      (solvedAt (R := rules (Clues.ofNat nc)) (oneHotGrid (gridOfNat n)))
      (_root_.Proof.start (rules (Clues.ofNat nc))) = true) :
    (Claim.unique (grid s) : Claim (puzzle c)).Holds := by
  subst hcn
  rw [grid_eq_ofNat s l hs n hn]
  exact unique_sound (P := puzzle _) (enc := oneHotGrid) _ (toExactCover _).inj
    (fun _ hf => satisfies_of_valid hf) (valid_of_bits hon hv) t h

/-- Two different solutions. -/
theorem multiple (c : Clues) (nc : Nat) (hcn : c = Clues.ofNat nc)
    (s₁ : String) (l₁ : List Char) (hs₁ : s₁ = String.ofList l₁) (n₁ : Nat)
    (hn₁ : n₁ = Clues.listNat l₁) (on₁ : Nat) (hon₁ : on₁ = mask (gridItems (gridOfNat n₁)))
    (hv₁ : validBits nc n₁ on₁ = true)
    (s₂ : String) (l₂ : List Char) (hs₂ : s₂ = String.ofList l₂) (n₂ : Nat)
    (hn₂ : n₂ = Clues.listNat l₂) (on₂ : Nat) (hon₂ : on₂ = mask (gridItems (gridOfNat n₂)))
    (hv₂ : validBits nc n₂ on₂ = true) (hne : differ n₁ n₂ = true) :
    (Claim.multiple (grid s₁) (grid s₂) : Claim (puzzle c)).Holds := by
  subst hcn
  rw [grid_eq_ofNat s₁ l₁ hs₁ n₁ hn₁, grid_eq_ofNat s₂ l₂ hs₂ n₂ hn₂]
  exact multiple_sound (P := puzzle _) (ne_of_differ hne) (valid_of_bits hon₁ hv₁)
    (valid_of_bits hon₂ hv₂)

end Sudoku.Proof
