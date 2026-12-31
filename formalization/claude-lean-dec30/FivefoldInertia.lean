import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# FivefoldInertia

The finite table `(h_g)` and the tame symbol bit computation from the section
"Residues" of the exceptional-line paper.

Model:
* Elements of `G = F_2^4` and characters in `G^∨` are naturals `0..15`.
* The group law is bitwise xor.
* The ordered basis is `1, 2, 4, 8`.
* `c(g)` is the dot product of bits, taken modulo two.

Everything is checked by kernel enumeration over these small domains.
No tabulated equation is assumed.
-/

namespace FivefoldInertia

/-- Bit `k` (`k = 0..3`) of a four-bit code. -/
def bit0' (n : Nat) : Nat := n % 2
def bit1' (n : Nat) : Nat := (n / 2) % 2
def bit2' (n : Nat) : Nat := (n / 4) % 2
def bit3' (n : Nat) : Nat := (n / 8) % 2

/-- The pairing `c(g)`: dot product of the bit vectors, modulo two. -/
def dot (c g : Nat) : Nat :=
  (bit0' c * bit0' g + bit1' c * bit1' g + bit2' c * bit2' g + bit3' c * bit3' g) % 2

/-- `u_i` from table (1), for `i = 1..5`. -/
def uf : Nat → Nat
  | 1 => 1
  | 2 => 4
  | 3 => 5
  | 4 => 9
  | 5 => 13
  | _ => 0

/-- `v_i` from table (1), for `i = 1..5`. -/
def vf : Nat → Nat
  | 1 => 2
  | 2 => 8
  | 3 => 15
  | 4 => 7
  | 5 => 6
  | _ => 0

/-- Commutator bit `b_i(g,h) = (u_i ∧ v_i)(g,h)`. -/
def b (i g h : Nat) : Nat :=
  (dot (uf i) g * dot (vf i) h + dot (uf i) h * dot (vf i) g) % 2

/-- Square bit `q_i(g) = u_i(g) v_i(g)`. -/
def q (i g : Nat) : Nat :=
  (dot (uf i) g * dot (vf i) g) % 2

/-- The table `(h_1, …, h_15) = (8,0,5,2,0,0,2,0,0,2,2,5,5,6,6)`.
The value at `g = 0` is set to `0`. -/
def hg : Nat → Nat
  | 1 => 8
  | 2 => 0
  | 3 => 5
  | 4 => 2
  | 5 => 0
  | 6 => 0
  | 7 => 2
  | 8 => 0
  | 9 => 0
  | 10 => 2
  | 11 => 2
  | 12 => 5
  | 13 => 5
  | 14 => 6
  | 15 => 6
  | _ => 0

/-- The parenthesis in the tame symbol formula:
`c(g)d(g) + c(g)d(h_g) + d(g)c(h_g)` modulo two. -/
def paren (c d g : Nat) : Nat :=
  (dot c g * dot d g + dot c g * dot d (hg g) + dot d g * dot c (hg g)) % 2

/-- Scope: the table `(h_g)` satisfies `b_i(g, h_g) = q_i(g)`
for all `g = 1..15` and all five pairs `i = 1..5`. -/
theorem table_correct :
    ∀ g, g < 16 → 1 ≤ g → ∀ i, i < 6 → 1 ≤ i → b i g (hg g) = q i g := by
  decide

/-- Uniqueness modulo `⟨g⟩`: for `g ≠ 0`, the solutions `h` of `b_i(g,h) = q_i(g)`
(for all `i`) are exactly `h_g` and `h_g + g`. -/
theorem table_unique_mod_g :
    ∀ g, g < 16 → 1 ≤ g → ∀ h, h < 16 →
      ((∀ i, i < 6 → 1 ≤ i → b i g h = q i g) ↔ (h = hg g ∨ h = hg g ^^^ g)) := by
  decide

/-- Scope: the parenthesis vanishes identically on all of `G` for `(c,d) = (2,8)`. -/
theorem paren_2_8_vanishes : ∀ g, g < 16 → paren 2 8 g = 0 := by
  decide

/-- For `(c,d) = (1,4)`, the parenthesis takes the values `0, 0, 1` at `g = 1, 2, 3`. -/
theorem paren_1_4_values :
    paren 1 4 1 = 0 ∧ paren 1 4 2 = 0 ∧ paren 1 4 3 = 1 := by
  decide

/-- No linear form `c'(g)` with `c' ∈ G^∨` cancels the three residues at `g = 1,2,3`. -/
theorem no_character_cancels :
    ∀ c', c' < 16 → ¬ (∀ g, g < 4 → 1 ≤ g → (paren 1 4 g + dot c' g) % 2 = 0) := by
  decide

/-- Scope: no additive (mod 2) function `f` on `G` cancels the residues
of `(1,4)` at `g = 1, 2, 3`. -/
theorem no_additive_form_cancels (f : Nat → Nat)
    (hf : ∀ a b, a < 16 → b < 16 → f (a ^^^ b) % 2 = (f a + f b) % 2) :
    ¬ (∀ g, 1 ≤ g → g ≤ 3 → (paren 1 4 g + f g) % 2 = 0) := by
  intro h
  have h3 := hf 1 2 (by norm_num) (by norm_num)
  have e : (1 : Nat) ^^^ 2 = 3 := by decide
  rw [e] at h3
  obtain ⟨p1, p2, p3⟩ := paren_1_4_values
  have a1 := h 1 (by norm_num) (by norm_num)
  have a2 := h 2 (by norm_num) (by norm_num)
  have a3 := h 3 (by norm_num) (by norm_num)
  rw [p1] at a1
  rw [p2] at a2
  rw [p3] at a3
  omega

end FivefoldInertia

#print axioms FivefoldInertia.table_correct
#print axioms FivefoldInertia.table_unique_mod_g
#print axioms FivefoldInertia.paren_2_8_vanishes
#print axioms FivefoldInertia.paren_1_4_values
#print axioms FivefoldInertia.no_character_cancels
#print axioms FivefoldInertia.no_additive_form_cancels
