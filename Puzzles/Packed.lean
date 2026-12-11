module
public import Puzzles.Basic

/-!
# Strings packed in numbers

The kernel reads a string literal slowly: it rebuilds the list of characters on every read.
A board written as a string is better read once into a number, and from then on through
`Nat.testBit`, which the kernel computes natively.

`Packed.bits p l` has bit `i` set when character `i` of `l` satisfies `p`. To read a string
literal `s` this way, the tactics write it as a list literal `l` with `s = String.ofList l`
(checked by `rfl`, cheaply) and compute `bits p l` (by `decide +kernel`).
-/

@[expose] public section

namespace Packed

/-- Bit `i` is set when character `i` of `l` satisfies `p`. -/
def bits (p : Char → Bool) : List Char → Nat
  | [] => 0
  | ch :: l => (bif p ch then 1 else 0) + 2 * bits p l

theorem testBit_bits (p : Char → Bool) (l : List Char) (i : Nat) :
    (bits p l).testBit i = (l[i]?.map p).getD false := by
  induction l generalizing i with
  | nil => simp [bits]
  | cons ch l ih =>
    cases i with
    | zero =>
      cases h : p ch <;> simp [bits, h, Nat.testBit_zero]
    | succ i =>
      rw [Nat.testBit_succ, show bits p (ch :: l) / 2 = bits p l by
        simp only [bits]; cases p ch <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega]
      simp [ih]

end Packed
