module
public import Puzzles.SudokuExactCover

/-!
# Solving a sudoku step by step

A human-style way to prove that a sudoku has a unique solution, or none. The state is a
set of `Marks`: for some `(cell, digit)` items we know that every solution has the item on,
or off. Each step adds marks; when every item is marked, the marks are the solution.

There are two kinds of goals:

* `Solving c m f`: knowing the marks `m`, show that `f` is the unique solution. `f` is left
  open until the end: the tactics `sudoku_start` and `sudoku_finish` (in
  `Puzzles.SudokuTactics`) fill it in from the marks.
* `Contra c m`: no solution agrees with the marks `m`. This is the goal inside a lookahead
  (`Solving.lookahead`: if marking an item off leads to a contradiction, it is on;
  `Solving.lookahead_off`: if marking it on does, it is off), and the
  goal when proving that there is no solution (`Contra.none`). It is closed by a
  contradiction rule (`Contra.peers_clash`, `Contra.no_digit`, `Contra.row_missing`, …).

Every step (`clues`, `cells`, `peers`, `lookahead`) works in both kinds of goals.

The tactics keep the marks as bitmasks (`Marks.ofBits`) and use the steps on bitmasks
(`Solving.start_bits`, `Solving.lookahead_bits`, …): placing a digit computes the new
bitmasks with a few operations on numbers, instead of re-reading the whole board.

While solving, the goal is shown as the board of marks (`Marks.board`): a decided cell
shows its digit, any other cell shows notes, with `·` for the digits marked off.
-/

@[expose] public section

namespace Sudoku

/-- What is known so far: `m i = some v` means every solution sets item `i` to `v`. -/
abbrev Marks := Cell × Digit → Option Bool

/-- Nothing known yet. -/
def Marks.empty : Marks := fun _ => none

/-- Item `i` set to `v`, the rest as in `m`. -/
def Marks.mark (i : Cell × Digit) (v : Bool) (m : Marks) : Marks :=
  fun j => if j = i then some v else m j

/-- The assignment `g` (in exact-cover form) agrees with the marks. -/
def Agrees (m : Marks) (g : Cell × Digit → Bool) : Prop :=
  ∀ i v, m i = some v → g i = v

/-- Every solution (in exact-cover form) agrees with the marks. -/
def Knows (c : Clues) (m : Marks) : Prop :=
  ∀ g, (cover c).toPuzzle.is_valid g → Agrees m g

/-- The goal while solving: knowing `m`, show that `f` is the unique solution. -/
def Solving (c : Clues) (m : Marks) (f : Cell → Digit) : Prop :=
  Knows c m → (Claim.unique f : Claim (puzzle c)).Holds

/-- The goal inside a lookahead: no solution agrees with the marks `m`. -/
def Contra (c : Clues) (m : Marks) : Prop :=
  ∀ g, (cover c).toPuzzle.is_valid g → Agrees m g → False

section
variable {c : Clues} {m : Marks} {f : Cell → Digit}

/-- Start solving with nothing known. -/
theorem Solving.start (h : Solving c Marks.empty f) :
    (Claim.unique f : Claim (puzzle c)).Holds :=
  h fun _ _ _ _ h => by simp [Marks.empty] at h

/-- No solution agrees with no marks: there is no solution. -/
theorem Contra.none (h : Contra c Marks.empty) : (Claim.none : Claim (puzzle c)).Holds :=
  fun _ hv => h _ (satisfies_of_valid hv) fun _ _ h => by simp [Marks.empty] at h

/-! ### Steps -/

/-- `F` adds only marks that every solution agreeing with the old marks agrees with. -/
def Step (c : Clues) (F : Marks → Marks) : Prop :=
  ∀ m g, (cover c).toPuzzle.is_valid g → Agrees m g → Agrees (F m) g

theorem Solving.step {F : Marks → Marks} (hF : Step c F) (h : Solving c (F m) f) :
    Solving c m f :=
  fun hk => h fun g hg => hF m g hg (hk g hg)

theorem Contra.step {F : Marks → Marks} (hF : Step c F) (h : Contra c (F m)) : Contra c m :=
  fun g hg ha => h g hg (hF m g hg ha)

/-- Mark every clue `(k, d)` on. -/
def markClues (c : Clues) (m : Marks) : Marks :=
  fun i => if c i.1 = some i.2 then some true else m i

/-- Clues are on. -/
theorem step_clues : Step c (markClues c) := fun m g hg ha i v hi => by
  unfold markClues at hi
  split at hi
  · cases hi
    exact clue_on hg ‹_›
  · exact ha i v hi

/-- Mark off every other digit of a cell that has a digit marked on. -/
def markCells (m : Marks) : Marks :=
  fun i => if (List.finRange 9).any (fun d' => d' != i.2 && m (i.1, d') == some true)
    then some false else m i

/-- A cell that holds `d'` holds no other digit. -/
theorem step_cells : Step c markCells := fun m g hg ha i v hi => by
  unfold markCells at hi
  split at hi
  · rename_i hex
    cases hi
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne,
      ne_eq, beq_iff_eq] at hex
    obtain ⟨d', hne, hd'⟩ := hex
    exact ExactCover.eliminate hg (.cell i.1) (i := (i.1, d')) (j := i)
      (by simp [Con.covers]) (by simp [Con.covers]) (fun h => hne (congrArg Prod.snd h))
      (ha _ _ hd')
  · exact ha i v hi

/-- Mark digit `d` off in a cell when a peer cell (same row, column or box) has `d` on. -/
def markPeers (m : Marks) : Marks := fun ((r, x), d) =>
  if (List.finRange 9).any (fun y => y != x && m ((r, y), d) == some true)
    || (List.finRange 9).any (fun y => y != r && m ((y, x), d) == some true)
    || (List.finRange 9).any (fun j =>
         boxCell (boxOf (r, x)) j != (r, x) && m (boxCell (boxOf (r, x)) j, d) == some true)
  then some false else m ((r, x), d)

/-- A digit that is in a cell is in no peer of that cell. -/
theorem step_peers : Step c markPeers := fun m g hg ha ⟨⟨r, x⟩, d⟩ v hi => by
  simp only [markPeers] at hi
  split at hi
  · rename_i hex
    cases hi
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hex
    rcases hex with (⟨y, hne, hy⟩ | ⟨y, hne, hy⟩) | ⟨j, hne, hj⟩
    · exact ExactCover.eliminate hg (.row r d) (i := ((r, y), d)) (j := ((r, x), d))
        (by simp [Con.covers]) (by simp [Con.covers]) (by simp [hne]) (ha _ _ hy)
    · exact ExactCover.eliminate hg (.col x d) (i := ((y, x), d)) (j := ((r, x), d))
        (by simp [Con.covers]) (by simp [Con.covers]) (by simp [hne]) (ha _ _ hy)
    · exact ExactCover.eliminate hg (.box (boxOf (r, x)) d)
        (i := (boxCell (boxOf (r, x)) j, d)) (j := ((r, x), d))
        (by simp [Con.covers, boxOf_boxCell]) (by simp [Con.covers]) (by simp [hne]) (ha _ _ hj)
  · exact ha _ v hi

theorem Solving.clues (h : Solving c (markClues c m) f) : Solving c m f := .step step_clues h
theorem Contra.clues (h : Contra c (markClues c m)) : Contra c m := .step step_clues h
theorem Solving.cells (h : Solving c (markCells m) f) : Solving c m f := .step step_cells h
theorem Contra.cells (h : Contra c (markCells m)) : Contra c m := .step step_cells h
theorem Solving.peers (h : Solving c (markPeers m) f) : Solving c m f := .step step_peers h
theorem Contra.peers (h : Contra c (markPeers m)) : Contra c m := .step step_peers h

/-! ### Lookahead -/

theorem agrees_mark {g : Cell × Digit → Bool} {i : Cell × Digit} (ha : Agrees m g) :
    Agrees (m.mark i (g i)) g := fun j v hj => by
  unfold Marks.mark at hj
  split at hj
  · cases hj
    subst j
    rfl
  · exact ha j v hj

/-- Every solution has item `i` either off or on. -/
theorem agrees_mark_cases {g : Cell × Digit → Bool} (i : Cell × Digit) (ha : Agrees m g) :
    Agrees (m.mark i false) g ∨ Agrees (m.mark i true) g := by
  have := agrees_mark (i := i) ha
  cases hgi : g i <;> rw [hgi] at this
  · exact .inl this
  · exact .inr this

/-- Lookahead: if marking `i` off leads to a contradiction (first goal), `i` is on. -/
theorem Solving.lookahead (i : Cell × Digit) (hoff : Contra c (m.mark i false))
    (h : Solving c (m.mark i true) f) : Solving c m f :=
  fun hk => h fun g hg => (agrees_mark_cases i (hk g hg)).resolve_left (hoff g hg)

/-- Lookahead inside a lookahead: if marking `i` off leads to a contradiction, `i` is on. -/
theorem Contra.lookahead (i : Cell × Digit) (hoff : Contra c (m.mark i false))
    (h : Contra c (m.mark i true)) : Contra c m :=
  fun g hg ha => (agrees_mark_cases i ha).elim (hoff g hg) (h g hg)

/-- Lookahead the other way: if marking `i` on leads to a contradiction (first goal), `i` is
off. -/
theorem Solving.lookahead_off (i : Cell × Digit) (hon : Contra c (m.mark i true))
    (h : Solving c (m.mark i false) f) : Solving c m f :=
  fun hk => h fun g hg => (agrees_mark_cases i (hk g hg)).resolve_right (hon g hg)

/-- Lookahead the other way, inside a lookahead. -/
theorem Contra.lookahead_off (i : Cell × Digit) (hon : Contra c (m.mark i true))
    (h : Contra c (m.mark i false)) : Contra c m :=
  fun g hg ha => (agrees_mark_cases i ha).elim (h g hg) (hon g hg)

/-! ### Normal form

Steps stack up: after a few, the marks are a deep term like
`markCells (Marks.mark i true (markCells …))`, and evaluating it (in the kernel, for
`decide`) costs about 10× more per `markCells` layer. `normalize` replaces the marks by the
same marks stored as two bitmasks, so the next step starts from a term that is cheap to
evaluate. The tactics run it after every step. -/

/-- The bit of item `((r, x), d)`: `(r * 9 + x) * 9 + d`, the order of `Marks.encode`. -/
def Marks.bit (i : Cell × Digit) : Nat := (i.1.1.val * 9 + i.1.2.val) * 9 + i.2.val

/-- Marks stored as bitmasks: item `i` is on if bit `Marks.bit i` of `on` is set, off if that
bit of `off` is set. -/
def Marks.ofBits (on off : Nat) : Marks := fun i =>
  if on.testBit (Marks.bit i) then some true
  else if off.testBit (Marks.bit i) then some false else none

theorem Solving.normalize (on off : Nat)
    (h : ∀ r x d : Fin 9, m ((r, x), d) = Marks.ofBits on off ((r, x), d))
    (hs : Solving c (Marks.ofBits on off) f) : Solving c m f :=
  (funext fun ((r, x), d) => h r x d : m = _) ▸ hs

theorem Contra.normalize (on off : Nat)
    (h : ∀ r x d : Fin 9, m ((r, x), d) = Marks.ofBits on off ((r, x), d))
    (hs : Contra c (Marks.ofBits on off)) : Contra c m :=
  (funext fun ((r, x), d) => h r x d : m = _) ▸ hs

/-! ### Steps on bitmasks

A step on marks stored as bitmasks computes the new bitmasks with a few operations on
numbers, which the kernel does natively, instead of reading the marks item by item. The
lemmas below are proved once; using one only costs computing the new numbers.

Placing a digit (`placeOn`, `placeOff`): item `i` on, and the other digits of its cell and
the same digit in the other cells of its row, column and box off. -/

theorem Marks.bit_inj {i j : Cell × Digit} (h : Marks.bit i = Marks.bit j) : i = j := by
  obtain ⟨⟨r, x⟩, d⟩ := i
  obtain ⟨⟨r', x'⟩, d'⟩ := j
  simp only [Marks.bit] at h
  have := r.isLt; have := x.isLt; have := d.isLt
  have := r'.isLt; have := x'.isLt; have := d'.isLt
  have h₁ : r.val = r'.val := by omega
  have h₂ : x.val = x'.val := by omega
  have h₃ : d.val = d'.val := by omega
  simp [Fin.ext h₁, Fin.ext h₂, Fin.ext h₃]

/-- The bitmask with the bits of the items in `l`. -/
def Marks.mask (l : List (Cell × Digit)) : Nat :=
  l.foldl (fun acc j => acc ||| 2 ^ Marks.bit j) 0

theorem Marks.testBit_foldl (l : List (Cell × Digit)) (acc n : Nat) :
    (l.foldl (fun acc j => acc ||| 2 ^ Marks.bit j) acc).testBit n =
      (acc.testBit n || l.any fun j => Marks.bit j == n) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl, ih, Nat.testBit_or, Nat.testBit_two_pow, List.any_cons]
    cases acc.testBit n <;> cases h : (Marks.bit a == n) <;> simp_all

theorem Marks.testBit_mask {l : List (Cell × Digit)} {j : Cell × Digit} :
    (Marks.mask l).testBit (Marks.bit j) = true ↔ j ∈ l := by
  simp only [Marks.mask, Marks.testBit_foldl, Nat.zero_testBit, Bool.false_or, List.any_eq_true,
    beq_iff_eq]
  exact ⟨fun ⟨a, ha, h⟩ => Marks.bit_inj h ▸ ha, fun h => ⟨j, h, rfl⟩⟩

/-- The items that `i` being on switches off, and `i` itself: its cell, and its digit in its
row, column and box. -/
def related (i : Cell × Digit) : List (Cell × Digit) :=
  (List.finRange 9).map (fun e => (i.1, e)) ++
  (List.finRange 9).map (fun y => ((i.1.1, y), i.2)) ++
  (List.finRange 9).map (fun y => ((y, i.1.2), i.2)) ++
  (List.finRange 9).map (fun j => (boxCell (boxOf i.1) j, i.2))

theorem off_of_related {g : Cell × Digit → Bool} (hg : (cover c).toPuzzle.is_valid g)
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
def Marks.rowUnit : Nat := 4731607904558235517441

/-- Bits of the 9 cells of a column (digit 0, column 0): `∑ r, 2 ^ (81 * r)`. -/
def Marks.colUnit : Nat :=
  1167984798111281975972140414126464956329959584774817500633911545450939078415135001842269096287259870371929439033588918494039604616244975783130639951473135664422345632834890477629229858611066306561

/-- Bits of the 9 cells of a box (digit 0, box 0): `∑ i j < 3, 2 ^ (81 * i + 9 * j)`. -/
def Marks.boxUnit : Nat := 1535494542225691871146501623492701001414383377362190849

/-- `Marks.mask (related i)` as a few shifts: what the kernel computes when placing. -/
def Marks.relatedMask (i : Cell × Digit) : Nat :=
  let r := i.1.1.val
  let x := i.1.2.val
  let d := i.2.val
  (511 <<< (9 * (r * 9 + x))) ||| (Marks.rowUnit <<< (81 * r + d)) |||
    (Marks.colUnit <<< (9 * x + d)) ||| (Marks.boxUnit <<< (243 * (r / 3) + 27 * (x / 3) + d))

theorem Marks.relatedMask_eq' :
    ∀ r x d : Fin 9, Marks.relatedMask ((r, x), d) = Marks.mask (related ((r, x), d)) := by
  decide +kernel

theorem Marks.relatedMask_eq (i : Cell × Digit) :
    Marks.relatedMask i = Marks.mask (related i) :=
  Marks.relatedMask_eq' i.1.1 i.1.2 i.2

/-- The `on` bitmask after placing item `i`. -/
def Marks.placeOn (i : Cell × Digit) (on : Nat) : Nat := on ||| 2 ^ Marks.bit i

/-- The `off` bitmask after placing item `i`. (`related i` has `i`; the xor clears it.) -/
def Marks.placeOff (i : Cell × Digit) (off : Nat) : Nat :=
  off ||| (Marks.relatedMask i ^^^ 2 ^ Marks.bit i)

theorem mem_related (i : Cell × Digit) : i ∈ related i := by
  simp [related]

/-- The `off` bitmask after marking item `i` off. -/
def Marks.markOff (i : Cell × Digit) (off : Nat) : Nat := off ||| 2 ^ Marks.bit i

section Bits
variable {g : Cell × Digit → Bool} {on off : Nat}

theorem agrees_ofBits (hon : ∀ j, on.testBit (Marks.bit j) = true → g j = true)
    (hoff : ∀ j, on.testBit (Marks.bit j) = false → off.testBit (Marks.bit j) = true →
      g j = false) : Agrees (Marks.ofBits on off) g := fun j v hj => by
  simp only [Marks.ofBits] at hj
  split at hj
  · cases hj; exact hon j ‹_›
  · split at hj
    · cases hj; exact hoff j (Bool.eq_false_iff.mpr ‹_›) ‹_›
    · cases hj

theorem Agrees.of_on (ha : Agrees (Marks.ofBits on off) g) {j : Cell × Digit}
    (h : on.testBit (Marks.bit j) = true) : g j = true :=
  ha j true (by simp [Marks.ofBits, h])

theorem Agrees.of_off (ha : Agrees (Marks.ofBits on off) g) {j : Cell × Digit}
    (h₁ : on.testBit (Marks.bit j) = false) (h₂ : off.testBit (Marks.bit j) = true) :
    g j = false :=
  ha j false (by simp [Marks.ofBits, h₁, h₂])

theorem agrees_place (hg : (cover c).toPuzzle.is_valid g) (ha : Agrees (Marks.ofBits on off) g)
    {i : Cell × Digit} (hi : g i = true) :
    Agrees (Marks.ofBits (Marks.placeOn i on) (Marks.placeOff i off)) g := by
  apply agrees_ofBits
  · intro j h
    simp only [Marks.placeOn, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h with h | h
    · exact ha.of_on h
    · exact Marks.bit_inj h ▸ hi
  · intro j h₁ h₂
    simp only [Marks.placeOn, Nat.testBit_or, Bool.or_eq_false_iff] at h₁
    simp only [Marks.placeOff, Nat.testBit_or, Bool.or_eq_true] at h₂
    rcases h₂ with h₂ | h₂
    · exact ha.of_off h₁.1 h₂
    · rw [Marks.relatedMask_eq, Nat.testBit_xor, Nat.testBit_two_pow] at h₂
      by_cases hji : j = i
      · subst hji
        simp [Marks.testBit_mask.mpr (mem_related j)] at h₂
      · have hb : Marks.bit i ≠ Marks.bit j := fun h => hji (Marks.bit_inj h).symm
        simp only [hb, decide_false, Bool.xor_false] at h₂
        exact off_of_related hg hi (Marks.testBit_mask.mp h₂) hji

theorem agrees_markOff (ha : Agrees (Marks.ofBits on off) g) {i : Cell × Digit}
    (hi : g i = false) : Agrees (Marks.ofBits on (Marks.markOff i off)) g := by
  apply agrees_ofBits
  · intro j h
    exact ha.of_on h
  · intro j h₁ h₂
    simp only [Marks.markOff, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at h₂
    rcases h₂ with h₂ | h₂
    · exact ha.of_off h₁ h₂
    · exact Marks.bit_inj h₂ ▸ hi

/-- Lookahead: if marking `i` off leads to a contradiction (first goal), place `i`. The new
bitmasks are given as numbers, with equations checked by `decide +kernel`. -/
theorem Solving.lookahead_bits (i : Cell × Digit) (off₁ on₂ off₂ : Nat)
    (h₁ : off₁ = Marks.markOff i off) (h₂ : on₂ = Marks.placeOn i on)
    (h₃ : off₂ = Marks.placeOff i off)
    (hoff : Contra c (Marks.ofBits on off₁)) (h : Solving c (Marks.ofBits on₂ off₂) f) :
    Solving c (Marks.ofBits on off) f := fun hk => h fun g hg => by
  have ha := hk g hg
  subst h₁ h₂ h₃
  cases hgi : g i
  · exact (hoff g hg (agrees_markOff ha hgi)).elim
  · exact agrees_place hg ha hgi

theorem Contra.lookahead_bits (i : Cell × Digit) (off₁ on₂ off₂ : Nat)
    (h₁ : off₁ = Marks.markOff i off) (h₂ : on₂ = Marks.placeOn i on)
    (h₃ : off₂ = Marks.placeOff i off)
    (hoff : Contra c (Marks.ofBits on off₁)) (h : Contra c (Marks.ofBits on₂ off₂)) :
    Contra c (Marks.ofBits on off) := fun g hg ha => by
  subst h₁ h₂ h₃
  cases hgi : g i
  · exact hoff g hg (agrees_markOff ha hgi)
  · exact h g hg (agrees_place hg ha hgi)

/-- Lookahead the other way: if placing `i` leads to a contradiction (first goal), mark `i`
off. -/
theorem Solving.lookahead_off_bits (i : Cell × Digit) (on₁ off₁ off₂ : Nat)
    (h₁ : on₁ = Marks.placeOn i on) (h₂ : off₁ = Marks.placeOff i off)
    (h₃ : off₂ = Marks.markOff i off)
    (hon : Contra c (Marks.ofBits on₁ off₁)) (h : Solving c (Marks.ofBits on off₂) f) :
    Solving c (Marks.ofBits on off) f := fun hk => h fun g hg => by
  have ha := hk g hg
  subst h₁ h₂ h₃
  cases hgi : g i
  · exact agrees_markOff ha hgi
  · exact (hon g hg (agrees_place hg ha hgi)).elim

theorem Contra.lookahead_off_bits (i : Cell × Digit) (on₁ off₁ off₂ : Nat)
    (h₁ : on₁ = Marks.placeOn i on) (h₂ : off₁ = Marks.placeOff i off)
    (h₃ : off₂ = Marks.markOff i off)
    (hon : Contra c (Marks.ofBits on₁ off₁)) (h : Contra c (Marks.ofBits on off₂)) :
    Contra c (Marks.ofBits on off) := fun g hg ha => by
  subst h₁ h₂ h₃
  cases hgi : g i
  · exact h g hg (agrees_markOff ha hgi)
  · exact hon g hg (agrees_place hg ha hgi)

/-- The items given by the clues. -/
def clueItems (c : Clues) : List (Cell × Digit) :=
  (List.finRange 9).flatMap fun r => (List.finRange 9).filterMap fun x =>
    (c (r, x)).map fun d => ((r, x), d)

theorem clue_of_mem_clueItems {i : Cell × Digit} (h : i ∈ clueItems c) : c i.1 = some i.2 := by
  simp only [clueItems, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
    Option.map_eq_some_iff] at h
  obtain ⟨r, x, d, hd, rfl⟩ := h
  exact hd

/-- Place every item of `l`, in order. -/
def Marks.placeAll : List (Cell × Digit) → Nat × Nat → Nat × Nat
  | [], s => s
  | i :: l, (on, off) => Marks.placeAll l (Marks.placeOn i on, Marks.placeOff i off)

theorem agrees_placeAll (hg : (cover c).toPuzzle.is_valid g) :
    ∀ (l : List (Cell × Digit)) (s : Nat × Nat), (∀ i ∈ l, g i = true) →
      Agrees (Marks.ofBits s.1 s.2) g →
      Agrees (Marks.ofBits (Marks.placeAll l s).1 (Marks.placeAll l s).2) g
  | [], _, _, ha => ha
  | i :: l, (_, _), hl, ha =>
    agrees_placeAll hg l _ (fun j hj => hl j (.tail _ hj))
      (agrees_place hg ha (hl i (.head _)))

theorem agrees_clues (hg : (cover c).toPuzzle.is_valid g) :
    Agrees (Marks.ofBits (Marks.placeAll (clueItems c) (0, 0)).1
      (Marks.placeAll (clueItems c) (0, 0)).2) g :=
  agrees_placeAll hg _ _ (fun _ hi => clue_on hg (clue_of_mem_clueItems hi))
    (agrees_ofBits (by simp) (by simp))

/-- Start solving with every clue placed. The clues (`hcn`, from `Clues.ofString_eq`) and the
bitmasks are given as numbers, with equations checked by `decide +kernel`. The new goal has
the clues as `Clues.ofNat nc`, so later steps never read the clue string again. -/
theorem Solving.start_bits (nc on off : Nat) (hcn : c = Clues.ofNat nc)
    (h₁ : on = (Marks.placeAll (clueItems (Clues.ofNat nc)) (0, 0)).1)
    (h₂ : off = (Marks.placeAll (clueItems (Clues.ofNat nc)) (0, 0)).2)
    (hs : Solving (Clues.ofNat nc) (Marks.ofBits on off) f) :
    (Claim.unique f : Claim (puzzle c)).Holds := by
  subst hcn h₁ h₂
  exact hs fun g hg => agrees_clues hg

/-- Start a proof that there is no solution, with every clue placed. -/
theorem Contra.none_bits (nc on off : Nat) (hcn : c = Clues.ofNat nc)
    (h₁ : on = (Marks.placeAll (clueItems (Clues.ofNat nc)) (0, 0)).1)
    (h₂ : off = (Marks.placeAll (clueItems (Clues.ofNat nc)) (0, 0)).2)
    (hs : Contra (Clues.ofNat nc) (Marks.ofBits on off)) :
    (Claim.none : Claim (puzzle c)).Holds := by
  subst hcn h₁ h₂
  exact fun _ hv => hs _ (satisfies_of_valid hv) (agrees_clues (satisfies_of_valid hv))

/-- The items whose bit is set in `on`. -/
def onItems (on : Nat) : List (Cell × Digit) :=
  (List.finRange 9).flatMap fun r => (List.finRange 9).flatMap fun x =>
    (List.finRange 9).filterMap fun d =>
      if on.testBit (Marks.bit ((r, x), d)) then some ((r, x), d) else none

theorem testBit_of_mem_onItems {i : Cell × Digit} (h : i ∈ onItems on) :
    on.testBit (Marks.bit i) = true := by
  simp only [onItems, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨r, x, d, hd, rfl⟩ := h
  exact hd

/-- Propagate: place again every item that is on (cells and peers, for the whole board).
The new bitmasks are given as numbers, with equations checked by `decide +kernel`. -/
theorem Solving.propagate_bits (on₂ off₂ : Nat)
    (h₁ : on₂ = (Marks.placeAll (onItems on) (on, off)).1)
    (h₂ : off₂ = (Marks.placeAll (onItems on) (on, off)).2)
    (h : Solving c (Marks.ofBits on₂ off₂) f) : Solving c (Marks.ofBits on off) f :=
  fun hk => h fun g hg => by
    subst h₁ h₂
    exact agrees_placeAll hg _ (on, off) (fun _ hi => (hk g hg).of_on (testBit_of_mem_onItems hi))
      (hk g hg)

theorem Contra.propagate_bits (on₂ off₂ : Nat)
    (h₁ : on₂ = (Marks.placeAll (onItems on) (on, off)).1)
    (h₂ : off₂ = (Marks.placeAll (onItems on) (on, off)).2)
    (h : Contra c (Marks.ofBits on₂ off₂)) : Contra c (Marks.ofBits on off) :=
  fun g hg ha => by
    subst h₁ h₂
    exact h g hg (agrees_placeAll hg _ (on, off) (fun _ hi => ha.of_on (testBit_of_mem_onItems hi))
      ha)

end Bits

/-! ### Contradictions -/

/-- Two items of one constraint are both on. -/
theorem Contra.clash (con : Con) {i j : Cell × Digit} (hi : Con.covers c con i = true)
    (hj : Con.covers c con j = true) (hne : i ≠ j) (hmi : m i = some true)
    (hmj : m j = some true) : Contra c m :=
  fun _ hg ha => hne ((hg con).2 i j hi hj (ha _ _ hmi) (ha _ _ hmj))

/-- Every item of an exact constraint is off. -/
theorem Contra.empty (con : Con) (hex : Con.exact c con = true)
    (hoff : ∀ j, Con.covers c con j = true → m j = some false) : Contra c m :=
  fun _ hg ha => by
    obtain ⟨j, hj, hon⟩ := (hg con).1 hex
    simp [ha _ _ (hoff j hj)] at hon

/-- Two peer cells hold the same digit. -/
theorem Contra.peers_clash (a b : Cell) (d : Digit) (hp : Peers a b)
    (ha : m (a, d) = some true) (hb : m (b, d) = some true) : Contra c m := by
  obtain ⟨hne, hu⟩ := hp
  have hne' : (a, d) ≠ (b, d) := fun h => hne (congrArg Prod.fst h)
  rcases hu with hr | hx | ⟨h₁, h₂⟩
  · exact .clash (.row a.1 d) (by simp [Con.covers]) (by simp [Con.covers, hr]) hne' ha hb
  · exact .clash (.col a.2 d) (by simp [Con.covers]) (by simp [Con.covers, hx]) hne' ha hb
  · exact .clash (.box (boxOf a) d) (by simp [Con.covers])
      (by simp [Con.covers, boxOf_eq h₁ h₂]) hne' ha hb

/-- A cell has no digit left. -/
theorem Contra.no_digit (k : Cell) (h : ∀ d, m (k, d) = some false) : Contra c m :=
  .empty (.cell k) rfl fun ⟨k', d⟩ hj => by
    simp only [Con.covers, beq_iff_eq] at hj
    subst hj
    exact h d

/-- Digit `d` has no place left in row `r`. -/
theorem Contra.row_missing (r : Fin 9) (d : Digit) (h : ∀ x, m ((r, x), d) = some false) :
    Contra c m :=
  .empty (.row r d) rfl fun ⟨⟨r', x⟩, d'⟩ hj => by
    simp only [Con.covers, Bool.and_eq_true, beq_iff_eq] at hj
    obtain ⟨rfl, rfl⟩ := hj
    exact h x

/-- Digit `d` has no place left in column `x`. -/
theorem Contra.col_missing (x : Fin 9) (d : Digit) (h : ∀ r, m ((r, x), d) = some false) :
    Contra c m :=
  .empty (.col x d) rfl fun ⟨⟨r, x'⟩, d'⟩ hj => by
    simp only [Con.covers, Bool.and_eq_true, beq_iff_eq] at hj
    obtain ⟨rfl, rfl⟩ := hj
    exact h r

/-- Digit `d` has no place left in box `b`. -/
theorem Contra.box_missing (b : Fin 9) (d : Digit)
    (h : ∀ k, boxOf k = b → m (k, d) = some false) : Contra c m :=
  .empty (.box b d) rfl fun ⟨k, d'⟩ hj => by
    simp only [Con.covers, Bool.and_eq_true, beq_iff_eq] at hj
    obtain ⟨hb, rfl⟩ := hj
    exact h k hb

end

/-! ### Finishing -/

/-- The marks are a complete, valid grid `f`: it is the unique solution. Both hypotheses
close with `decide +kernel`. -/
theorem Solving.finish {c : Clues} {m : Marks} {f : Cell → Digit}
    (hm : ∀ r x d : Fin 9, m ((r, x), d) = some (oneHotGrid f ((r, x), d))) (hv : Valid c f) :
    Solving c m f := fun hk =>
  (toExactCover c).holds_of_map (.unique f)
    ⟨satisfies_of_valid hv, fun g hg => funext fun ((r, x), d) => hk g hg _ _ (hm r x d)⟩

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

theorem Marks.bit_lt (j : Cell × Digit) : Marks.bit j < 729 := by
  obtain ⟨⟨r, x⟩, d⟩ := j
  have := r.isLt; have := x.isLt; have := d.isLt
  simp only [Marks.bit]
  omega

set_option exponentiation.threshold 729 in
/-- All 729 bits. -/
def Marks.allBits : Nat := 2 ^ 729 - 1

/-- Complete marks for the grid `f`, checked on whole bitmasks: `on` has exactly the items of
`f`, and every item is on or off. -/
theorem ofBits_of_grid {on off : Nat} {f : Cell → Digit} (hon : on = Marks.mask (gridItems f))
    (hoff : off ||| on = Marks.allBits) :
    ∀ r x d : Fin 9, Marks.ofBits on off ((r, x), d) = some (decide (f (r, x) = d)) := by
  intro r x d
  have hb := Marks.bit_lt ((r, x), d)
  simp only [Marks.ofBits]
  by_cases h : f (r, x) = d
  · have h₁ : on.testBit (Marks.bit ((r, x), d)) = true := by
      rw [hon, Marks.testBit_mask, mem_gridItems]; exact h
    simp [h₁, h]
  · have h₁ : on.testBit (Marks.bit ((r, x), d)) = false := by
      rw [hon]; apply Bool.eq_false_iff.mpr; rw [Ne, Marks.testBit_mask, mem_gridItems]; exact h
    have h₂ : off.testBit (Marks.bit ((r, x), d)) = true := by
      have := congrArg (·.testBit (Marks.bit ((r, x), d))) hoff
      rw [Marks.allBits, Nat.testBit_or, Nat.testBit_two_pow_sub_one, h₁, Bool.or_false,
        decide_eq_true hb] at this
      exact this
    simp [h₁, h₂, h]

theorem testBit_related {i j : Cell × Digit} (hj : j ∈ related i) (hne : j ≠ i) :
    (Marks.relatedMask i ^^^ 2 ^ Marks.bit i).testBit (Marks.bit j) = true := by
  have h : Marks.bit i ≠ Marks.bit j := fun h => hne (Marks.bit_inj h).symm
  rw [Nat.testBit_xor, Nat.testBit_two_pow, Marks.relatedMask_eq,
    (Marks.testBit_mask).mpr hj, decide_eq_false h]
  rfl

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
theorem peers_of_bits {on : Nat} {f : Cell → Digit} (hon : on = Marks.mask (gridItems f))
    (h : (gridItems f).all (fun i => on &&& (Marks.relatedMask i ^^^ 2 ^ Marks.bit i) == 0)
      = true) :
    ∀ a b, Peers a b → f a ≠ f b := by
  intro a b hp hab
  have hi : (a, f a) ∈ gridItems f := mem_gridItems.mpr rfl
  have hj : (b, f a) ∈ gridItems f := mem_gridItems.mpr hab.symm
  have h₀ := List.all_eq_true.mp h _ hi
  have hne : (b, f a) ≠ (a, f a) := fun e => hp.1 (Prod.mk.inj e).1.symm
  have h₁ := testBit_related (mem_related_of_peers (f a) hp) hne
  have h₂ : on.testBit (Marks.bit (b, f a)) = true := by rw [hon, Marks.testBit_mask]; exact hj
  have h₃ := congrArg (·.testBit (Marks.bit (b, f a))) (beq_iff_eq.mp h₀)
  simp only [Nat.testBit_and, h₁, h₂, Nat.zero_testBit, Bool.and_self] at h₃
  exact Bool.noConfusion h₃

/-- Read clues `c` as a number: `hcn` from `Clues.ofString_eq`. -/
theorem Solving.ofNat_clues {c : Clues} {m : Marks} {f : Cell → Digit} (nc : Nat)
    (hcn : c = Clues.ofNat nc) (h : Solving (Clues.ofNat nc) m f) : Solving c m f :=
  hcn ▸ h

/-- `Solving.finish` for the grid `grid s`, with the grid and the clues packed in numbers
`n` and `nc`: every check reads them from the numbers. The string is read as the list literal
`l` (see `Clues.ofString_list`); all hypotheses close with `decide +kernel`. -/
theorem Solving.finish_fast {on off : Nat} (s : String) (l : List Char)
    (hs : s = String.ofList l) (n nc : Nat) (hn : n = Clues.listNat l)
    (hon : on = Marks.mask (gridItems (gridOfNat n))) (hoff : off ||| on = Marks.allBits)
    (hc : ∀ r x : Fin 9,
      (Clues.ofNat nc (r, x)).all (fun v => decide (gridOfNat n (r, x) = v)) = true)
    (hp : (gridItems (gridOfNat n)).all
      (fun i => on &&& (Marks.relatedMask i ^^^ 2 ^ Marks.bit i) == 0) = true) :
    Solving (Clues.ofNat nc) (Marks.ofBits on off) (grid s) := by
  rw [grid_eq s n (by rw [hs, String.toList_ofList]; exact hn)]
  refine Solving.finish (ofBits_of_grid hon hoff) ⟨fun ⟨r, x⟩ v hv => ?_, peers_of_bits hon hp⟩
  simpa [hv] using hc r x

/-- 81 characters, row-major: the digit marked on in each cell, `.` if none is. -/
def Marks.render (m : Marks) : String :=
  String.ofList <| (List.finRange 9).flatMap fun r => (List.finRange 9).map fun col =>
    match (List.finRange 9).find? fun d => m ((r, col), d) == some true with
    | some d => Char.ofNat ('1'.toNat + d.val)
    | none => '.'

/-! ### Display -/

/-- 729 characters, item `(cell, digit)` in row-major order: `1` on, `0` off, `?` unknown.
Read by the panel in `Puzzles.SudokuWidget`. -/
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
