module
public import Puzzles.Binairo.Basic
public import Puzzles.Lookahead.Basic

/-!
# Solving Binairo+ by lookahead

Binairo+ is already boolean: an item is a cell, on when it is black. `rules s` plugs it into
`Puzzles.Lookahead.Basic`. Setting a cell forces nothing else (`onMask` and `offMask` are
empty): everything is found by lookahead, with these contradictions:

* `Lookahead.Contra.overlap`: a cell marked both colors (a lookahead against a given cell);
* `Contra.right`, `Contra.down`: a `=` or `x` sign is broken;
* `Contra.three_row`, `Contra.three_col`: three consecutive cells of the same color;
* `Contra.row_excess`, `Contra.col_excess`: more than half of a row or column has one color.

`start` and `start_none` begin a proof from the givens; `finish` ends it with the marked
coloring.
-/

@[expose] public section

namespace Binairo

variable {rows cols : Nat}

/-- Binairo+ with spec `s` for lookahead. -/
def rules (s : Spec rows cols) : Lookahead.Rules (Cell rows cols) where
  Valid := Valid s
  bit := bit
  bit_inj := bit_inj
  items := allCells
  mem_items := mem_allCells
  onMask _ _ := 0
  offMask _ _ := 0
  onMask_sound _ _ _ _ h := by simp at h
  offMask_sound _ _ _ _ h := by simp at h
  givens := allCells.filterMap fun k => (s.given k).map fun v => (k, v)
  givens_sound g hg p hp := by
    simp only [List.mem_filterMap, Option.map_eq_some_iff] at hp
    obtain ⟨k, -, v, hv, rfl⟩ := hp
    exact hg.1 k v hv

variable {s : Spec rows cols} {on off : Nat}

/-! ### Contradictions -/

namespace Contra

/-- The sign `v` between `(r, c)` and its right neighbour is broken: they are marked `a`, `b`. -/
theorem right (r : Fin rows) (c : Fin cols) (h : c.val + 1 < cols) (v a b : Bool)
    (hs : s.right (r, c) = some v) (ha : (rules s).Marked on off (r, c) a = true)
    (hb : (rules s).Marked on off (r, ⟨c.val + 1, h⟩) b = true) (hne : (a == b) = !v) :
    Lookahead.Contra (rules s) on off := fun f hv hf => by
  have := (show Valid s f from hv).2.1 r c h v hs
  rw [hf.marked ha, hf.marked hb, hne] at this
  cases v <;> simp at this

/-- The sign `v` between `(r, c)` and the cell below is broken: they are marked `a`, `b`. -/
theorem down (r : Fin rows) (c : Fin cols) (h : r.val + 1 < rows) (v a b : Bool)
    (hs : s.down (r, c) = some v) (ha : (rules s).Marked on off (r, c) a = true)
    (hb : (rules s).Marked on off (⟨r.val + 1, h⟩, c) b = true) (hne : (a == b) = !v) :
    Lookahead.Contra (rules s) on off := fun f hv hf => by
  have := (show Valid s f from hv).2.2.1 r c h v hs
  rw [hf.marked ha, hf.marked hb, hne] at this
  cases v <;> simp at this

/-- Three consecutive cells of row `r`, from column `c`, are marked `v`. -/
theorem three_row (r : Fin rows) (c : Fin cols) (h : c.val + 2 < cols) (v : Bool)
    (h₁ : (rules s).Marked on off (r, c) v = true)
    (h₂ : (rules s).Marked on off (r, ⟨c.val + 1, by omega⟩) v = true)
    (h₃ : (rules s).Marked on off (r, ⟨c.val + 2, h⟩) v = true) :
    Lookahead.Contra (rules s) on off := fun f hv hf =>
  (show Valid s f from hv).2.2.2.2.2.1 r c h
    ⟨(hf.marked h₁).trans (hf.marked h₂).symm, (hf.marked h₂).trans (hf.marked h₃).symm⟩

/-- Three consecutive cells of column `c`, from row `r`, are marked `v`. -/
theorem three_col (r : Fin rows) (c : Fin cols) (h : r.val + 2 < rows) (v : Bool)
    (h₁ : (rules s).Marked on off (r, c) v = true)
    (h₂ : (rules s).Marked on off (⟨r.val + 1, by omega⟩, c) v = true)
    (h₃ : (rules s).Marked on off (⟨r.val + 2, h⟩, c) v = true) :
    Lookahead.Contra (rules s) on off := fun f hv hf =>
  (show Valid s f from hv).2.2.2.2.2.2 r c h
    ⟨(hf.marked h₁).trans (hf.marked h₂).symm, (hf.marked h₂).trans (hf.marked h₃).symm⟩

/-- More than half of row `r` is marked `v`. -/
theorem row_excess (r : Fin rows) (v : Bool)
    (h : cols < 2 * (List.finRange cols).countP fun c => (rules s).Marked on off (r, c) v) :
    Lookahead.Contra (rules s) on off := fun f hv hf => by
  have hb := (show Valid s f from hv).2.2.2.1 r v
  have : ((List.finRange cols).countP fun c => (rules s).Marked on off (r, c) v) ≤
      rowCount f r v :=
    List.countP_mono_left fun c _ hc => by simp [hf.marked hc]
  omega

/-- More than half of column `c` is marked `v`. -/
theorem col_excess (c : Fin cols) (v : Bool)
    (h : rows < 2 * (List.finRange rows).countP fun r => (rules s).Marked on off (r, c) v) :
    Lookahead.Contra (rules s) on off := fun f hv hf => by
  have hb := (show Valid s f from hv).2.2.2.2.1 c v
  have : ((List.finRange rows).countP fun r => (rules s).Marked on off (r, c) v) ≤
      colCount f c v :=
    List.countP_mono_left fun r _ hr => by simp [hf.marked hr]
  omega

end Contra

/-! ### Starting and finishing -/

/-- Start solving `s`, read as the bitmasks `p` (`hp`, from `Spec.ofString_eq`), with the
givens marked. All hypotheses but the last close with `decide +kernel`. The new goal has the
spec as `Spec.ofPacked p`, so later steps never read the picture again. -/
theorem start {f : Cell rows cols → Bool} (p : Packed) (hp : s = Spec.ofPacked p) (on off : Nat)
    (h₁ : on = ((rules (Spec.ofPacked (rows := rows) (cols := cols) p)).setAll (rules (Spec.ofPacked (rows := rows) (cols := cols) p)).givens (0, 0)).1)
    (h₂ : off = ((rules (Spec.ofPacked (rows := rows) (cols := cols) p)).setAll (rules (Spec.ofPacked (rows := rows) (cols := cols) p)).givens (0, 0)).2)
    (h : Lookahead.Solving (rules (Spec.ofPacked (rows := rows) (cols := cols) p)) on off
      (Claim.unique f : Claim (puzzle (Spec.ofPacked (rows := rows) (cols := cols) p))).Holds) :
    (Claim.unique f : Claim (puzzle s)).Holds := by
  subst hp
  exact h (Lookahead.known_start on off h₁ h₂)

/-- Start a proof that `s` has no solution: find a contradiction from the givens. -/
theorem start_none (p : Packed) (hp : s = Spec.ofPacked p) (on off : Nat)
    (h₁ : on = ((rules (Spec.ofPacked (rows := rows) (cols := cols) p)).setAll (rules (Spec.ofPacked (rows := rows) (cols := cols) p)).givens (0, 0)).1)
    (h₂ : off = ((rules (Spec.ofPacked (rows := rows) (cols := cols) p)).setAll (rules (Spec.ofPacked (rows := rows) (cols := cols) p)).givens (0, 0)).2)
    (h : Lookahead.Contra (rules (Spec.ofPacked (rows := rows) (cols := cols) p)) on off) :
    (Claim.none : Claim (puzzle s)).Holds := by
  subst hp
  exact Lookahead.Contra.none (P := puzzle _) (enc := id) (fun _ hf => hf)
    (Lookahead.known_start on off h₁ h₂) h

/-- Finish: the marks are the coloring `grid str`, which is valid. The coloring is read as the
number `n` from the list literal `l`; all hypotheses close with `decide +kernel`. -/
theorem finish {p : Packed} (str : String) (l : List Char) (hs : str = String.ofList l)
    (n : Nat) (hn : n = Packed.bits (· == '1') l)
    (hv : Valid (Spec.ofPacked (rows := rows) (cols := cols) p) (gridOfNat n))
    (hm : ((rules (Spec.ofPacked (rows := rows) (cols := cols) p)).items.all
      fun k => (rules (Spec.ofPacked (rows := rows) (cols := cols) p)).Marked on off k (gridOfNat n k)) = true) :
    Lookahead.Solving (rules (Spec.ofPacked (rows := rows) (cols := cols) p)) on off
      (Claim.unique (grid str) : Claim (puzzle (Spec.ofPacked (rows := rows) (cols := cols) p))).Holds := by
  rw [grid_eq str l hs n hn]
  exact Lookahead.Solving.finish (P := puzzle _) (enc := id) Function.injective_id
    (fun _ hf => hf) hv hm

end Binairo
