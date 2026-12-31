import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Combinatorial / parity core of Proposition `crt` (threefolds.tex).

The geometric specialization (Kummer characters, reduction at the collision
prime, valuations of the colliding factors at the two points above the
collision) is NOT formalized. It is isolated as the input hypothesis `hv`:
for every edge `x — y` we are given integral valuations `val x y : V → ℤ`
which are odd exactly at the two endpoints, and the geometric argument
supplies the parity tests `htest` (the weighted dot product is even, i.e.
zero in `ZMod 2`). What we prove: with a connected graph, these tests force
all membership bits to agree (subset empty or full), and conversely the two
constant bit vectors pass all tests.
-/

namespace HyperellipticCut

open Relation

lemma cast_odd (n : ℤ) (h : Odd n) : (n : ZMod 2) = 1 := by
  obtain ⟨k, rfl⟩ := h
  push_cast
  rw [show (2 : ZMod 2) = 0 by decide]
  ring

lemma cast_not_odd (n : ℤ) (h : ¬ Odd n) : (n : ZMod 2) = 0 := by
  rw [Int.not_odd_iff_even] at h
  obtain ⟨k, rfl⟩ := h
  push_cast
  have : (k : ZMod 2) + k = 2 * k := by ring
  rw [this, show (2 : ZMod 2) = 0 by decide]
  ring

/-- In a connected graph (reflexive transitive closure relates every pair),
a proper nonempty subset has a crossing edge. -/
theorem crossing_edge {V : Type*} {r : V → V → Prop}
    (hconn : ∀ a b, ReflTransGen r a b) (S : Set V)
    (hne : ∃ a, a ∈ S) (hprop : ∃ b, b ∉ S) :
    ∃ x y, r x y ∧ x ∈ S ∧ y ∉ S := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, hb⟩ := hprop
  have h := hconn a b
  revert hb
  induction h with
  | refl => intro hb; exact absurd ha hb
  | @tail c d _ hcd ih =>
    intro hd
    by_cases hc : c ∈ S
    · exact ⟨c, d, hcd, hc, hd⟩
    · exact ih hc

/-- The dot product along an edge test reduces to the sum of the two endpoint bits. -/
lemma dot_eq {V : Type*} [Fintype V] (c : V → ZMod 2) (v : V → ℤ) (x y : V)
    (hxy : x ≠ y) (hv : ∀ w, Odd (v w) ↔ (w = x ∨ w = y)) :
    ∑ w, c w * (v w : ZMod 2) = c x + c y := by
  classical
  have hterm : ∀ w, c w * (v w : ZMod 2)
      = (if w = x then c x else 0) + (if w = y then c y else 0) := by
    intro w
    by_cases hx : w = x
    · rw [hx]
      have h1 := cast_odd (v x) ((hv x).2 (Or.inl rfl))
      simp [h1, hxy]
    · by_cases hy : w = y
      · rw [hy]
        have h1 := cast_odd (v y) ((hv y).2 (Or.inr rfl))
        simp [h1, Ne.symm hxy]
      · have h0 : (v w : ZMod 2) = 0 := cast_not_odd _ (fun h => by
          rcases (hv w).1 h with h | h
          · exact hx h
          · exact hy h)
        simp [h0, hx, hy]
  rw [Finset.sum_congr rfl (fun w _ => hterm w), Finset.sum_add_distrib]
  simp

/-- Scope: parity test of Proposition `crt`, geometric input as hypotheses.
For a connected graph with irreflexive edges on a finite vertex type and
edge valuations odd exactly at both endpoints, a bit vector passes all
edge parity tests iff it is constant (the two constants). -/
theorem parity_test_iff {V : Type*} [Fintype V] {r : V → V → Prop}
    (hconn : ∀ a b, ReflTransGen r a b)
    (hirr : ∀ x y, r x y → x ≠ y)
    (val : V → V → V → ℤ)
    (hv : ∀ x y, r x y → ∀ w, Odd (val x y w) ↔ (w = x ∨ w = y))
    (c : V → ZMod 2) :
    (∀ x y, r x y → ∑ w, c w * (val x y w : ZMod 2) = 0) ↔ (∀ a b, c a = c b) := by
  have h2 : ∀ u v : ZMod 2, u + v = 0 → u = v := by decide
  have hkk : ∀ k : ZMod 2, k + k = 0 := by decide
  constructor
  · intro htest a b
    by_contra hab
    obtain ⟨x, y, hxy, hx, hy⟩ :=
      crossing_edge hconn {w | c w = c a} ⟨a, rfl⟩ ⟨b, fun h => hab h.symm⟩
    have ht := htest x y hxy
    rw [dot_eq c (val x y) x y (hirr x y hxy) (hv x y hxy)] at ht
    apply hy
    show c y = c a
    rw [← h2 _ _ ht]
    exact hx
  · intro hconst x y hxy
    rw [dot_eq c (val x y) x y (hirr x y hxy) (hv x y hxy), hconst y x]
    exact hkk _

/-- Scope: the forward direction alone (tests even ⇒ all bits agree). -/
theorem bits_agree {V : Type*} [Fintype V] {r : V → V → Prop}
    (hconn : ∀ a b, ReflTransGen r a b)
    (hirr : ∀ x y, r x y → x ≠ y)
    (val : V → V → V → ℤ)
    (hv : ∀ x y, r x y → ∀ w, Odd (val x y w) ↔ (w = x ∨ w = y))
    (c : V → ZMod 2)
    (htest : ∀ x y, r x y → ∑ w, c w * (val x y w : ZMod 2) = 0) :
    ∀ a b, c a = c b :=
  (parity_test_iff hconn hirr val hv c).1 htest

end HyperellipticCut

#print axioms HyperellipticCut.crossing_edge
#print axioms HyperellipticCut.parity_test_iff
#print axioms HyperellipticCut.bits_agree
