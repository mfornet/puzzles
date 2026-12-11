module
public import Puzzles.Sudoku.ExactCover
public import Puzzles.Lookahead.Basic

/-!
# Solving a sudoku step by step

Sudoku plugged into the game-independent lookahead of `Puzzles.Lookahead.Basic`. An item is a
`(cell, digit)` pair of the exact-cover form (`Puzzles.Sudoku.ExactCover`), on when the cell
holds the digit. `rules c`:

* numbers item `((r, x), d)` as bit `(r * 9 + x) * 9 + d` (`bit`);
* placing a digit (setting its item on) switches off the other digits of its cell and the same
  digit in the rest of its row, column and box (`relatedMask`, a few shifts of constants);
* the clues are the givens.

The contradictions specific to sudoku: a cell with no digit left (`Contra.no_digit`), a digit
with no place left in a row, column or box (`Contra.row_missing`, …), and two peers with the
same digit (`Contra.peers_clash`).

`start` and `start_none` begin a proof from the clues, read as a number (`Clues.ofNat`);
`finish_fast` ends it, checking the final grid on bitmasks.

While solving, goals are shown as the board of marks (`Marks.board`): a decided cell shows its
digit, any other cell shows notes, with `·` for the digits marked off.
-/

@[expose] public section

namespace Sudoku

/-! ### Items as bits -/

/-- The bit of item `((r, x), d)`: `(r * 9 + x) * 9 + d`. -/
def bit (i : Cell × Digit) : Nat := (i.1.1.val * 9 + i.1.2.val) * 9 + i.2.val

theorem bit_inj {i j : Cell × Digit} (h : bit i = bit j) : i = j := by
  obtain ⟨⟨r, x⟩, d⟩ := i
  obtain ⟨⟨r', x'⟩, d'⟩ := j
  simp only [bit] at h
  have := r.isLt; have := x.isLt; have := d.isLt
  have := r'.isLt; have := x'.isLt; have := d'.isLt
  have h₁ : r.val = r'.val := by omega
  have h₂ : x.val = x'.val := by omega
  have h₃ : d.val = d'.val := by omega
  simp [Fin.ext h₁, Fin.ext h₂, Fin.ext h₃]

theorem bit_lt (j : Cell × Digit) : bit j < 729 := by
  obtain ⟨⟨r, x⟩, d⟩ := j
  have := r.isLt; have := x.isLt; have := d.isLt
  simp only [bit]
  omega

/-- The bitmask with the bits of the items in `l`. -/
def mask (l : List (Cell × Digit)) : Nat :=
  l.foldl (fun acc j => acc ||| 2 ^ bit j) 0

theorem testBit_foldl (l : List (Cell × Digit)) (acc n : Nat) :
    (l.foldl (fun acc j => acc ||| 2 ^ bit j) acc).testBit n =
      (acc.testBit n || l.any fun j => bit j == n) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl, ih, Nat.testBit_or, Nat.testBit_two_pow, List.any_cons]
    cases acc.testBit n <;> cases h : (bit a == n) <;> simp_all

theorem testBit_mask {l : List (Cell × Digit)} {j : Cell × Digit} :
    (mask l).testBit (bit j) = true ↔ j ∈ l := by
  simp only [mask, testBit_foldl, Nat.zero_testBit, Bool.false_or, List.any_eq_true,
    beq_iff_eq]
  exact ⟨fun ⟨a, ha, h⟩ => bit_inj h ▸ ha, fun h => ⟨j, h, rfl⟩⟩

/-- Every item, row by row. -/
def allItems : List (Cell × Digit) :=
  (List.finRange 9).flatMap fun r => (List.finRange 9).flatMap fun x =>
    (List.finRange 9).map fun d => ((r, x), d)

theorem mem_allItems (i : Cell × Digit) : i ∈ allItems := by simp [allItems]

/-! ### Placing a digit -/

/-- The items that `i` being on switches off, and `i` itself: its cell, and its digit in its
row, column and box. -/
def related (i : Cell × Digit) : List (Cell × Digit) :=
  (List.finRange 9).map (fun e => (i.1, e)) ++
  (List.finRange 9).map (fun y => ((i.1.1, y), i.2)) ++
  (List.finRange 9).map (fun y => ((y, i.1.2), i.2)) ++
  (List.finRange 9).map (fun j => (boxCell (boxOf i.1) j, i.2))

theorem mem_related (i : Cell × Digit) : i ∈ related i := by
  simp [related]

theorem off_of_related {c : Clues} {g : Cell × Digit → Bool} (hg : (cover c).toPuzzle.is_valid g)
    {i j : Cell × Digit} (hi : g i = true) (hj : j ∈ related i) (hne : j ≠ i) : g j = false := by
  obtain ⟨⟨r, x⟩, d⟩ := i
  simp only [related, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hj
  rcases hj with ((⟨e, rfl⟩ | ⟨y, rfl⟩) | ⟨y, rfl⟩) | ⟨b, rfl⟩
  · exact ExactCover.eliminate hg (.cell (r, x)) (by simp [Con.covers]) (by simp [Con.covers])
      (Ne.symm hne) hi
  · exact ExactCover.eliminate hg (.row r d) (by simp [Con.covers]) (by simp [Con.covers])
      (Ne.symm hne) hi
  · exact ExactCover.eliminate hg (.col x d) (by simp [Con.covers]) (by simp [Con.covers])
      (Ne.symm hne) hi
  · exact ExactCover.eliminate hg (.box (boxOf (r, x)) d) (by simp [Con.covers])
      (by simp [Con.covers, boxOf_boxCell]) (Ne.symm hne) hi

/-- Bits of the 9 cells of a row (digit 0, row 0): `∑ x, 2 ^ (9 * x)`. -/
def rowUnit : Nat := 4731607904558235517441

/-- Bits of the 9 cells of a column (digit 0, column 0): `∑ r, 2 ^ (81 * r)`. -/
def colUnit : Nat :=
  1167984798111281975972140414126464956329959584774817500633911545450939078415135001842269096287259870371929439033588918494039604616244975783130639951473135664422345632834890477629229858611066306561

/-- Bits of the 9 cells of a box (digit 0, box 0): `∑ i j < 3, 2 ^ (81 * i + 9 * j)`. -/
def boxUnit : Nat := 1535494542225691871146501623492701001414383377362190849

/-- `mask (related i)` as a few shifts: what the kernel computes when placing. -/
def relatedMask (i : Cell × Digit) : Nat :=
  let r := i.1.1.val
  let x := i.1.2.val
  let d := i.2.val
  (511 <<< (9 * (r * 9 + x))) ||| (rowUnit <<< (81 * r + d)) |||
    (colUnit <<< (9 * x + d)) ||| (boxUnit <<< (243 * (r / 3) + 27 * (x / 3) + d))

theorem relatedMask_eq' :
    ∀ r x d : Fin 9, relatedMask ((r, x), d) = mask (related ((r, x), d)) := by
  decide +kernel

theorem relatedMask_eq (i : Cell × Digit) : relatedMask i = mask (related i) :=
  relatedMask_eq' i.1.1 i.1.2 i.2

theorem testBit_related {i j : Cell × Digit} (hj : j ∈ related i) (hne : j ≠ i) :
    (relatedMask i ^^^ 2 ^ bit i).testBit (bit j) = true := by
  have h : bit i ≠ bit j := fun h => hne (bit_inj h).symm
  rw [Nat.testBit_xor, Nat.testBit_two_pow, relatedMask_eq, testBit_mask.mpr hj,
    decide_eq_false h]
  rfl

/-- The clues, as items. -/
def clueItems (c : Clues) : List (Cell × Digit) :=
  (List.finRange 9).flatMap fun r => (List.finRange 9).filterMap fun x =>
    (c (r, x)).map fun d => ((r, x), d)

theorem clue_of_mem_clueItems {c : Clues} {i : Cell × Digit} (h : i ∈ clueItems c) :
    c i.1 = some i.2 := by
  simp only [clueItems, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
    Option.map_eq_some_iff] at h
  obtain ⟨r, x, d, hd, rfl⟩ := h
  exact hd

/-- Sudoku with clues `c` for lookahead: placing a digit rules out its cell and its digit in its
row, column and box. -/
def rules (c : Clues) : Lookahead.Rules (Cell × Digit) where
  Valid := (cover c).toPuzzle.is_valid
  bit := bit
  bit_inj := bit_inj
  items := allItems
  mem_items := mem_allItems
  onMask _ _ := 0
  offMask i v := bif v then relatedMask i ^^^ 2 ^ bit i else 0
  onMask_sound _ _ _ _ h := by simp at h
  offMask_sound g hg i j h := by
    cases hgi : g i
    · simp [hgi] at h
    · rw [hgi, Bool.cond_true, relatedMask_eq, Nat.testBit_xor, Nat.testBit_two_pow] at h
      by_cases hji : j = i
      · subst hji
        simp [testBit_mask.mpr (mem_related j)] at h
      · have hb : bit i ≠ bit j := fun h => hji (bit_inj h).symm
        simp only [hb, decide_false, Bool.xor_false] at h
        exact off_of_related hg hgi (testBit_mask.mp h) hji
  givens := (clueItems c).map fun i => (i, true)
  givens_sound g hg p hp := by
    simp only [List.mem_map] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    exact clue_on hg (clue_of_mem_clueItems hi)

/-! ### Contradictions -/

section Contra
variable {c : Clues} {on off : Nat}

/-- Two items of one constraint are both on. -/
theorem Contra.clash (con : Con) {i j : Cell × Digit} (hi : Con.covers c con i = true)
    (hj : Con.covers c con j = true) (hne : i ≠ j) (hmi : on.testBit (bit i) = true)
    (hmj : on.testBit (bit j) = true) : Lookahead.Contra (rules c) on off :=
  fun _ hg hf => hne ((hg con).2 i j hi hj ((hf i).1 hmi) ((hf j).1 hmj))

/-- Every item of an exact constraint is off. -/
theorem Contra.empty (con : Con) (hex : Con.exact c con = true)
    (hoff : ∀ j, Con.covers c con j = true → off.testBit (bit j) = true) :
    Lookahead.Contra (rules c) on off :=
  fun _ hg hf => by
    obtain ⟨j, hj, hon⟩ := (hg con).1 hex
    have := (hf j).2 (hoff j hj)
    simp_all

/-- Two peer cells hold the same digit. -/
theorem Contra.peers_clash (a b : Cell) (d : Digit) (hp : Peers a b)
    (ha : on.testBit (bit (a, d)) = true) (hb : on.testBit (bit (b, d)) = true) :
    Lookahead.Contra (rules c) on off := by
  obtain ⟨hne, hu⟩ := hp
  have hne' : (a, d) ≠ (b, d) := fun h => hne (congrArg Prod.fst h)
  rcases hu with hr | hx | ⟨h₁, h₂⟩
  · exact Contra.clash (.row a.1 d) (by simp [Con.covers]) (by simp [Con.covers, hr]) hne' ha hb
  · exact Contra.clash (.col a.2 d) (by simp [Con.covers]) (by simp [Con.covers, hx]) hne' ha hb
  · exact Contra.clash (.box (boxOf a) d) (by simp [Con.covers])
      (by simp [Con.covers, boxOf_eq h₁ h₂]) hne' ha hb

/-- A cell has no digit left. -/
theorem Contra.no_digit (k : Cell) (h : ∀ d, off.testBit (bit (k, d)) = true) :
    Lookahead.Contra (rules c) on off :=
  Contra.empty (.cell k) rfl fun ⟨k', d⟩ hj => by
    simp only [Con.covers, beq_iff_eq] at hj
    subst hj
    exact h d

/-- Digit `d` has no place left in row `r`. -/
theorem Contra.row_missing (r : Fin 9) (d : Digit) (h : ∀ x, off.testBit (bit ((r, x), d)) = true) :
    Lookahead.Contra (rules c) on off :=
  Contra.empty (.row r d) rfl fun ⟨⟨r', x⟩, d'⟩ hj => by
    simp only [Con.covers, Bool.and_eq_true, beq_iff_eq] at hj
    obtain ⟨rfl, rfl⟩ := hj
    exact h x

/-- Digit `d` has no place left in column `x`. -/
theorem Contra.col_missing (x : Fin 9) (d : Digit) (h : ∀ r, off.testBit (bit ((r, x), d)) = true) :
    Lookahead.Contra (rules c) on off :=
  Contra.empty (.col x d) rfl fun ⟨⟨r, x'⟩, d'⟩ hj => by
    simp only [Con.covers, Bool.and_eq_true, beq_iff_eq] at hj
    obtain ⟨rfl, rfl⟩ := hj
    exact h r

/-- Digit `d` has no place left in box `b`. -/
theorem Contra.box_missing (b : Fin 9) (d : Digit)
    (h : ∀ k, boxOf k = b → off.testBit (bit (k, d)) = true) : Lookahead.Contra (rules c) on off :=
  Contra.empty (.box b d) rfl fun ⟨k, d'⟩ hj => by
    simp only [Con.covers, Bool.and_eq_true, beq_iff_eq] at hj
    obtain ⟨hb, rfl⟩ := hj
    exact h k hb

end Contra

/-! ### Starting -/

/-- Start solving with every clue placed. The clues (`hcn`, from `Clues.ofString_eq`) and the
bitmasks are given as numbers, with equations checked by `decide +kernel`. The new goal has
the clues as `Clues.ofNat nc`, so later steps never read the clue string again. -/
theorem start {c : Clues} {f : Cell → Digit} (nc on off : Nat) (hcn : c = Clues.ofNat nc)
    (h₁ : on = ((rules (Clues.ofNat nc)).setAll (rules (Clues.ofNat nc)).givens (0, 0)).1)
    (h₂ : off = ((rules (Clues.ofNat nc)).setAll (rules (Clues.ofNat nc)).givens (0, 0)).2)
    (hs : Lookahead.Solving (rules (Clues.ofNat nc)) on off
      (Claim.unique f : Claim (puzzle (Clues.ofNat nc))).Holds) :
    (Claim.unique f : Claim (puzzle c)).Holds := by
  subst hcn
  exact hs (Lookahead.known_start on off h₁ h₂)

/-- Start a proof that there is no solution, with every clue placed. -/
theorem start_none {c : Clues} (nc on off : Nat) (hcn : c = Clues.ofNat nc)
    (h₁ : on = ((rules (Clues.ofNat nc)).setAll (rules (Clues.ofNat nc)).givens (0, 0)).1)
    (h₂ : off = ((rules (Clues.ofNat nc)).setAll (rules (Clues.ofNat nc)).givens (0, 0)).2)
    (hs : Lookahead.Contra (rules (Clues.ofNat nc)) on off) :
    (Claim.none : Claim (puzzle c)).Holds := by
  subst hcn
  exact Lookahead.Contra.none (P := puzzle _) (enc := oneHotGrid)
    (fun _ hf => satisfies_of_valid hf) (Lookahead.known_start on off h₁ h₂) hs

/-! ### Finishing -/

/-- A full grid packed in a number, as `Clues.ofNat`: reading a cell costs two operations on
numbers. -/
def gridOfNat (n : Nat) (k : Cell) : Digit := (Clues.ofNat n k).getD 0

theorem grid_eq (s : String) (n : Nat) (h : n = Clues.listNat s.toList) :
    grid s = gridOfNat n := by
  funext k
  simp [grid, gridOfNat, Clues.ofString_eq s n h]

theorem exists_boxCell : ∀ a : Cell, ∃ j, boxCell (boxOf a) j = a := by decide

/-- The items of a full grid `f`: `(k, f k)` for every cell. -/
def gridItems (f : Cell → Digit) : List (Cell × Digit) :=
  (List.finRange 9).flatMap fun r => (List.finRange 9).map fun x => ((r, x), f (r, x))

theorem mem_gridItems {f : Cell → Digit} {j : Cell × Digit} : j ∈ gridItems f ↔ f j.1 = j.2 := by
  obtain ⟨⟨r, x⟩, d⟩ := j
  simp only [gridItems, List.mem_flatMap, List.mem_finRange, List.mem_map, true_and,
    Prod.mk.injEq]
  constructor
  · rintro ⟨r', x', ⟨rfl, rfl⟩, rfl⟩; rfl
  · rintro rfl; exact ⟨r, x, ⟨rfl, rfl⟩, rfl⟩

set_option exponentiation.threshold 729 in
/-- All 729 bits. -/
def allBits : Nat := 2 ^ 729 - 1

/-- Complete marks for the grid `f`, checked on whole bitmasks: `on` has exactly the items of
`f`, and every item is on or off. -/
theorem marked_of_grid {c : Clues} {on off : Nat} {f : Cell → Digit}
    (hon : on = mask (gridItems f)) (hoff : off ||| on = allBits) (j : Cell × Digit) :
    (rules c).Marked on off j (oneHotGrid f j) = true := by
  have hb := bit_lt j
  show (bif oneHotGrid f j then on else off).testBit (bit j) = true
  by_cases h : f j.1 = j.2
  · simp only [oneHotGrid, h, decide_true, Bool.cond_true]
    rw [hon, testBit_mask, mem_gridItems]
    exact h
  · simp only [oneHotGrid, h, decide_false, Bool.cond_false]
    have h₁ : on.testBit (bit j) = false := by
      rw [hon]; apply Bool.eq_false_iff.mpr; rw [Ne, testBit_mask, mem_gridItems]; exact h
    have := congrArg (·.testBit (bit j)) hoff
    rw [allBits, Nat.testBit_or, Nat.testBit_two_pow_sub_one, h₁, Bool.or_false,
      decide_eq_true hb] at this
    exact this

theorem mem_related_of_peers {a b : Cell} (d : Digit) (h : Peers a b) :
    (b, d) ∈ related (a, d) := by
  obtain ⟨-, hr | hx | ⟨h₁, h₂⟩⟩ := h
  · simp only [related, List.mem_append, List.mem_map, List.mem_finRange, true_and]
    exact .inl (.inl (.inr ⟨b.2, by rw [hr]⟩))
  · simp only [related, List.mem_append, List.mem_map, List.mem_finRange, true_and]
    exact .inl (.inr ⟨b.1, by rw [hx]⟩)
  · simp only [related, List.mem_append, List.mem_map, List.mem_finRange, true_and]
    obtain ⟨j, hj⟩ := exists_boxCell b
    exact .inr ⟨j, by rw [boxOf_eq h₁ h₂, hj]⟩

/-- No two peers of the grid share a digit, checked on the bitmask `on` of its items: no item
of the grid has another item of the grid among the items it rules out. One number operation
per cell. -/
theorem peers_of_bits {on : Nat} {f : Cell → Digit} (hon : on = mask (gridItems f))
    (h : (gridItems f).all (fun i => on &&& (relatedMask i ^^^ 2 ^ bit i) == 0) = true) :
    ∀ a b, Peers a b → f a ≠ f b := by
  intro a b hp hab
  have hi : (a, f a) ∈ gridItems f := mem_gridItems.mpr rfl
  have hj : (b, f a) ∈ gridItems f := mem_gridItems.mpr hab.symm
  have h₀ := List.all_eq_true.mp h _ hi
  have hne : (b, f a) ≠ (a, f a) := fun e => hp.1 (Prod.mk.inj e).1.symm
  have h₁ := testBit_related (mem_related_of_peers (f a) hp) hne
  have h₂ : on.testBit (bit (b, f a)) = true := by rw [hon, testBit_mask]; exact hj
  have h₃ := congrArg (·.testBit (bit (b, f a))) (beq_iff_eq.mp h₀)
  simp only [Nat.testBit_and, h₁, h₂, Nat.zero_testBit, Bool.and_self] at h₃
  exact Bool.noConfusion h₃

/-- Finish: the marks are the grid `grid s`, which is valid. The grid and the clues are packed
in numbers `n` and `nc`, and every check reads them from the numbers. The string is read as the
list literal `l` (see `Clues.ofString_list`); all hypotheses close with `decide +kernel`. -/
theorem finish_fast {on off : Nat} (s : String) (l : List Char)
    (hs : s = String.ofList l) (n nc : Nat) (hn : n = Clues.listNat l)
    (hon : on = mask (gridItems (gridOfNat n))) (hoff : off ||| on = allBits)
    (hc : ∀ r x : Fin 9,
      (Clues.ofNat nc (r, x)).all (fun v => decide (gridOfNat n (r, x) = v)) = true)
    (hp : (gridItems (gridOfNat n)).all
      (fun i => on &&& (relatedMask i ^^^ 2 ^ bit i) == 0) = true) :
    Lookahead.Solving (rules (Clues.ofNat nc)) on off
      (Claim.unique (grid s) : Claim (puzzle (Clues.ofNat nc))).Holds := by
  rw [grid_eq s n (by rw [hs, String.toList_ofList]; exact hn)]
  refine Lookahead.Solving.finish_of (P := puzzle _) (enc := oneHotGrid) (toExactCover _).inj
    (fun _ hf => satisfies_of_valid hf) ⟨fun ⟨r, x⟩ v hv => ?_, peers_of_bits hon hp⟩
    (marked_of_grid hon hoff)
  simpa [hv] using hc r x

/-! ### Display -/

/-- Marks item by item: `some true` on, `some false` off, `none` unknown. Only for display. -/
abbrev Marks := Cell × Digit → Option Bool

/-- The marks of the bitmasks `on`, `off` (an item in both shows as on). -/
def Marks.ofBits (on off : Nat) : Marks := fun i =>
  if on.testBit (bit i) then some true
  else if off.testBit (bit i) then some false else none

/-- 81 characters, row-major: the digit marked on in each cell, `.` if none is. -/
def Marks.render (m : Marks) : String :=
  String.ofList <| (List.finRange 9).flatMap fun r => (List.finRange 9).map fun col =>
    match (List.finRange 9).find? fun d => m ((r, col), d) == some true with
    | some d => Char.ofNat ('1'.toNat + d.val)
    | none => '.'

/-- 729 characters, item `(cell, digit)` in row-major order: `1` on, `0` off, `?` unknown.
Read by the panel in `Puzzles.Sudoku.Widget`. -/
def Marks.encode (m : Marks) : String :=
  String.ofList <| (List.finRange 9).flatMap fun r => (List.finRange 9).flatMap fun x =>
    (List.finRange 9).map fun d => match m ((r, x), d) with
      | some true => '1' | some false => '0' | none => '?'

/-- The digit of cell `k` if it is decided: one digit on, every other digit off. -/
def Marks.decided (m : Marks) (k : Cell) : Option Digit :=
  match (List.finRange 9).filter (fun d => m (k, d) == some true) with
  | [d] => if (List.finRange 9).all (fun d' => d' == d || m (k, d') == some false)
           then some d else none
  | _ => none

/-- Cell `k` as three lines of three characters: the digit alone if decided, otherwise
notes, with `·` for the digits marked off. -/
def Marks.cellLines (m : Marks) (k : Cell) : List String :=
  match m.decided k with
  | some d => ["   ", s!" {d.val + 1} ", "   "]
  | none => (List.finRange 3).map fun r => String.ofList <| (List.finRange 3).map fun x =>
      let d : Digit := ⟨r.val * 3 + x.val, by omega⟩
      if m (k, d) == some false then '·' else Char.ofNat ('1'.toNat + d.val)

/-- The whole board, one line of text per line of the picture. -/
def Marks.board (m : Marks) : String :=
  let cellRow (r : Fin 9) : List String := (List.finRange 3).map fun line =>
    " ┃ ".intercalate <| (List.finRange 3).map fun b =>
      " ".intercalate <| (List.finRange 3).map fun i =>
        (m.cellLines (r, ⟨b.val * 3 + i.val, by omega⟩)).getD line.val "???"
  let gap := "".pushn ' ' 12 ++ "┃" ++ "".pushn ' ' 13 ++ "┃"
  let sep := "".pushn '━' 12 ++ "╋" ++ "".pushn '━' 13 ++ "╋" ++ "".pushn '━' 12
  let lines := (List.finRange 9).flatMap fun r =>
    (if r.val = 0 then [] else if r.val % 3 = 0 then [sep] else [gap]) ++ cellRow r
  -- No trailing spaces, so the board can be pasted into a `#guard_msgs` test.
  "\n".intercalate <| lines.map fun l => String.ofList (l.toList.reverse.dropWhile (· == ' ')).reverse

end Sudoku
