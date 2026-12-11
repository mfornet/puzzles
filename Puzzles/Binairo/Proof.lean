module
public import Puzzles.Binairo.Solving
public import Puzzles.Proof.Tree

/-!
# Binairo+ proof trees

The Binairo+ half of checking proofs made in the web app (`Puzzles.Proof.Tree`). An item is a
cell, with bit `r * cols + c` (`Binairo.bit`), on when black. The contradiction rules are those
of `Puzzles.Binairo.Solving` (colors and signs as `0`/`1` in the JSON: `1` is black, and `=`):

| JSON                     | `Rule`       | lemma                  |
|--------------------------|--------------|------------------------|
| `right [r, c, v, a, b]`  | `right`      | `Contra.right`         |
| `down [r, c, v, a, b]`   | `down`       | `Contra.down`          |
| `threeRow [r, c, v]`     | `threeRow`   | `Contra.three_row`     |
| `threeCol [r, c, v]`     | `threeCol`   | `Contra.three_col`     |
| `rowExcess [r, v]`       | `rowExcess`  | `Contra.row_excess`    |
| `colExcess [c, v]`       | `colExcess`  | `Contra.col_excess`    |

`unique`, `none` and `multiple` prove the claims; `#check_proof` builds them.
-/

@[expose] public section

namespace Binairo.Proof

open Lookahead
open _root_.Proof (Tree solvedAt empty_sound unique_sound multiple_sound)

/-- A Binairo+ contradiction rule, with 0-based rows and columns. -/
inductive Rule where
  | right (r c : Nat) (v a b : Bool)
  | down (r c : Nat) (v a b : Bool)
  | threeRow (r c : Nat) (v : Bool)
  | threeCol (r c : Nat) (v : Bool)
  | rowExcess (r : Nat) (v : Bool)
  | colExcess (c : Nat) (v : Bool)
  deriving Inhabited, Repr

variable {rows cols : Nat}

/-- The cell with bit `n`. -/
def item (n : Nat) : Option (Cell rows cols) :=
  if h : n < rows * cols then
    have hc : 0 < cols := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
    some (⟨n / cols, (Nat.div_lt_iff_lt_mul hc).mpr h⟩, ⟨n % cols, Nat.mod_lt _ hc⟩)
  else none

/-- Do the marks break rule `r` of the spec `s`? -/
def Rule.check (s : Spec rows cols) (on off : Nat) : Rule → Bool
  | .right r c v a b =>
    if h : r < rows ∧ c + 1 < cols then
      s.right (⟨r, h.1⟩, ⟨c, by omega⟩) == some v &&
      (rules s).Marked on off (⟨r, h.1⟩, ⟨c, by omega⟩) a &&
      (rules s).Marked on off (⟨r, h.1⟩, ⟨c + 1, h.2⟩) b && ((a == b) == !v)
    else false
  | .down r c v a b =>
    if h : r + 1 < rows ∧ c < cols then
      s.down (⟨r, by omega⟩, ⟨c, h.2⟩) == some v &&
      (rules s).Marked on off (⟨r, by omega⟩, ⟨c, h.2⟩) a &&
      (rules s).Marked on off (⟨r + 1, h.1⟩, ⟨c, h.2⟩) b && ((a == b) == !v)
    else false
  | .threeRow r c v =>
    if h : r < rows ∧ c + 2 < cols then
      (rules s).Marked on off (⟨r, h.1⟩, ⟨c, by omega⟩) v &&
      (rules s).Marked on off (⟨r, h.1⟩, ⟨c + 1, by omega⟩) v &&
      (rules s).Marked on off (⟨r, h.1⟩, ⟨c + 2, h.2⟩) v
    else false
  | .threeCol r c v =>
    if h : r + 2 < rows ∧ c < cols then
      (rules s).Marked on off (⟨r, by omega⟩, ⟨c, h.2⟩) v &&
      (rules s).Marked on off (⟨r + 1, by omega⟩, ⟨c, h.2⟩) v &&
      (rules s).Marked on off (⟨r + 2, h.1⟩, ⟨c, h.2⟩) v
    else false
  | .rowExcess r v =>
    if h : r < rows then
      decide (cols < 2 * (List.finRange cols).countP fun c =>
        (rules s).Marked on off (⟨r, h⟩, c) v)
    else false
  | .colExcess c v =>
    if h : c < cols then
      decide (rows < 2 * (List.finRange rows).countP fun r =>
        (rules s).Marked on off (r, ⟨c, h⟩) v)
    else false

theorem Rule.check_sound {s : Spec rows cols} (r : Rule) (on off : Nat)
    (h : r.check s on off = true) : Contra (rules s) on off := by
  cases r with
  | right r c v a b =>
    simp only [Rule.check] at h
    split at h
    · rename_i hrc
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact Binairo.Contra.right ⟨r, hrc.1⟩ ⟨c, by omega⟩ hrc.2 v a b h.1.1.1 h.1.1.2 h.1.2 h.2
    · cases h
  | down r c v a b =>
    simp only [Rule.check] at h
    split at h
    · rename_i hrc
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact Binairo.Contra.down ⟨r, by omega⟩ ⟨c, hrc.2⟩ hrc.1 v a b h.1.1.1 h.1.1.2 h.1.2 h.2
    · cases h
  | threeRow r c v =>
    simp only [Rule.check] at h
    split at h
    · rename_i hrc
      simp only [Bool.and_eq_true] at h
      exact Binairo.Contra.three_row ⟨r, hrc.1⟩ ⟨c, by omega⟩ hrc.2 v h.1.1 h.1.2 h.2
    · cases h
  | threeCol r c v =>
    simp only [Rule.check] at h
    split at h
    · rename_i hrc
      simp only [Bool.and_eq_true] at h
      exact Binairo.Contra.three_col ⟨r, by omega⟩ ⟨c, hrc.2⟩ hrc.1 v h.1.1 h.1.2 h.2
    · cases h
  | rowExcess r v =>
    simp only [Rule.check] at h
    split at h
    · exact Binairo.Contra.row_excess _ v (of_decide_eq_true h)
    · cases h
  | colExcess c v =>
    simp only [Rule.check] at h
    split at h
    · exact Binairo.Contra.col_excess _ v (of_decide_eq_true h)
    · cases h

/-- Checking Binairo+ proof trees for the spec `s`. -/
def checker (s : Spec rows cols) : _root_.Proof.Checker (rules s) Rule where
  item := item
  rule r on off := r.check s on off
  rule_sound r on off h := r.check_sound on off h

/-- Two colorings differ in some cell. -/
def differ (n₁ n₂ : Nat) : Bool :=
  (allCells : List (Cell rows cols)).any fun k => gridOfNat n₁ k != gridOfNat n₂ k

theorem ne_of_differ {n₁ n₂ : Nat} (h : differ (rows := rows) (cols := cols) n₁ n₂ = true) :
    (gridOfNat n₁ : Cell rows cols → Bool) ≠ gridOfNat n₂ := by
  intro he
  obtain ⟨k, -, hk⟩ := List.any_eq_true.mp h
  simp [he] at hk

/-! ### The claims

Each takes the spec `s` with `hp : s = Spec.ofPacked p` (from `Spec.ofString_eq`), and each
coloring `grid str` with its characters `l` and number `n` (as `finish`). -/

/-- No solution: a tree with no `solved` leaf. -/
theorem none (s : Spec rows cols) (p : Packed) (hp : s = Spec.ofPacked p) (t : Tree Rule)
    (h : t.check (checker (Spec.ofPacked (rows := rows) (cols := cols) p)) (fun _ _ => false)
      (_root_.Proof.start (rules (Spec.ofPacked (rows := rows) (cols := cols) p))) = true) :
    (Claim.none : Claim (puzzle s)).Holds := by
  subst hp
  exact empty_sound (P := puzzle _) (enc := id) _ (fun _ hf => hf) t h

/-- `grid str` is the only solution: a tree whose `solved` leaves are that coloring. -/
theorem unique (s : Spec rows cols) (p : Packed) (hp : s = Spec.ofPacked p)
    (str : String) (l : List Char) (hs : str = String.ofList l) (n : Nat)
    (hn : n = Packed.bits (· == '1') l)
    (hv : decide (Valid (Spec.ofPacked p) (gridOfNat (rows := rows) (cols := cols) n)) = true)
    (t : Tree Rule)
    (h : t.check (checker (Spec.ofPacked (rows := rows) (cols := cols) p))
      (solvedAt (R := rules (Spec.ofPacked (rows := rows) (cols := cols) p)) (gridOfNat n))
      (_root_.Proof.start (rules (Spec.ofPacked (rows := rows) (cols := cols) p))) = true) :
    (Claim.unique (grid str) : Claim (puzzle s)).Holds := by
  subst hp
  rw [grid_eq str l hs n hn]
  exact unique_sound (P := puzzle _) (enc := id) _ Function.injective_id (fun _ hf => hf)
    (of_decide_eq_true hv) t h

/-- Two different solutions. -/
theorem multiple (s : Spec rows cols) (p : Packed) (hp : s = Spec.ofPacked p)
    (str₁ : String) (l₁ : List Char) (hs₁ : str₁ = String.ofList l₁) (n₁ : Nat)
    (hn₁ : n₁ = Packed.bits (· == '1') l₁)
    (hv₁ : decide (Valid (Spec.ofPacked p) (gridOfNat (rows := rows) (cols := cols) n₁)) = true)
    (str₂ : String) (l₂ : List Char) (hs₂ : str₂ = String.ofList l₂) (n₂ : Nat)
    (hn₂ : n₂ = Packed.bits (· == '1') l₂)
    (hv₂ : decide (Valid (Spec.ofPacked p) (gridOfNat (rows := rows) (cols := cols) n₂)) = true)
    (hne : differ (rows := rows) (cols := cols) n₁ n₂ = true) :
    (Claim.multiple (grid str₁) (grid str₂) : Claim (puzzle s)).Holds := by
  subst hp
  rw [grid_eq str₁ l₁ hs₁ n₁ hn₁, grid_eq str₂ l₂ hs₂ n₂ hn₂]
  exact multiple_sound (P := puzzle _) (ne_of_differ hne) (of_decide_eq_true hv₁)
    (of_decide_eq_true hv₂)

end Binairo.Proof
