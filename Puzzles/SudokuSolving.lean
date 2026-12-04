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
