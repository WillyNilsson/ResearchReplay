import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# FreeLatticeLift

This file formalizes the finite nilpotent elimination behind the surjectivity of `s`
(conclusion of Theorem `main`). We work in arbitrary additive commutative groups
`U`, `T` with `s : U →+ T`, `V : T →+ T`, `W : U →+ U` and `s ∘ W = V ∘ s`.

* `lift_iterate`: if every `x` is `s u + V y`, then for every `n` every `x` is
  `s u + V^[n] y`.
* `surj_mod_subgroup` and `surj_mod_p`: if `range V^[n] ⊆ P` (for example `P = pT`),
  then `s` is surjective modulo `P`.
* `surj_of_bounded`: surjectivity modulo `p` together with a bounded `p`-primary
  cokernel (`p^r • T ⊆ range s`) gives integral surjectivity.
* `surj_of_nakayama`: the same conclusion from an abstract Nakayama hypothesis on `T`.
  Nakayama's lemma itself, for the unbounded lattice case, is not proved here. It is
  isolated as the explicit hypothesis `hN`.

Nilpotence of `V` is assumed only modulo `p` (`V^[n] T ⊆ pT`), not on all of `T`.
-/

namespace FreeLatticeLift

variable {U T : Type*} [AddCommGroup U] [AddCommGroup T]

lemma iter_add (V : T →+ T) : ∀ n (a b : T), V^[n] (a + b) = V^[n] a + V^[n] b := by
  intro n
  induction n with
  | zero => intro a b; rfl
  | succ n ih =>
    intro a b
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, map_add, ih]

lemma iterate_comm (s : U →+ T) (V : T →+ T) (W : U →+ U)
    (hc : ∀ u, s (W u) = V (s u)) : ∀ n u, s (W^[n] u) = V^[n] (s u) := by
  intro n
  induction n with
  | zero => intro u; rfl
  | succ n ih =>
    intro u
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hc]

/-- Scope: iterated lifting. If `T = s U + V T` and `sW = Vs`, then `T = s U + V^[n] T`
for every `n`. -/
theorem lift_iterate (s : U →+ T) (V : T →+ T) (W : U →+ U)
    (hc : ∀ u, s (W u) = V (s u))
    (h : ∀ x, ∃ u y, x = s u + V y) :
    ∀ n x, ∃ u y, x = s u + V^[n] y := by
  intro n
  induction n with
  | zero => intro x; exact ⟨0, x, by simp⟩
  | succ n ih =>
    intro x
    obtain ⟨u, y, hx⟩ := ih x
    obtain ⟨u', y', hy⟩ := h y
    refine ⟨u + W^[n] u', y', ?_⟩
    rw [hx, hy, iter_add, map_add, Function.iterate_succ_apply,
      iterate_comm s V W hc n u']
    abel

/-- Surjectivity modulo any subgroup `P` containing `range V^[n]`. -/
theorem surj_mod_subgroup (s : U →+ T) (V : T →+ T) (W : U →+ U)
    (hc : ∀ u, s (W u) = V (s u))
    (h : ∀ x, ∃ u y, x = s u + V y)
    (P : AddSubgroup T) (n : ℕ) (hP : ∀ y, V^[n] y ∈ P) :
    ∀ x, ∃ u, x - s u ∈ P := by
  intro x
  obtain ⟨u, y, hx⟩ := lift_iterate s V W hc h n x
  refine ⟨u, ?_⟩
  have e : s u + V^[n] y - s u = V^[n] y := by abel
  rw [hx, e]
  exact hP y

/-- Surjectivity modulo `p`, assuming only `V^[n] T ⊆ pT`. -/
theorem surj_mod_p (s : U →+ T) (V : T →+ T) (W : U →+ U)
    (hc : ∀ u, s (W u) = V (s u))
    (h : ∀ x, ∃ u y, x = s u + V y)
    (p n : ℕ) (hp : ∀ y, ∃ t, V^[n] y = p • t) :
    ∀ x, ∃ u t, x = s u + p • t := by
  intro x
  obtain ⟨u, y, hx⟩ := lift_iterate s V W hc h n x
  obtain ⟨t, ht⟩ := hp y
  exact ⟨u, t, by rw [hx, ht]⟩

lemma lift_pow (s : U →+ T) (p : ℕ) (hmod : ∀ x, ∃ u t, x = s u + p • t) :
    ∀ k x, ∃ u t, x = s u + (p ^ k) • t := by
  intro k
  induction k with
  | zero => intro x; exact ⟨0, x, by simp⟩
  | succ k ih =>
    intro x
    obtain ⟨u, t, hx⟩ := ih x
    obtain ⟨u', t', ht⟩ := hmod t
    refine ⟨u + p ^ k • u', t', ?_⟩
    rw [hx, ht, smul_add, map_add, map_nsmul, smul_smul, ← pow_succ]
    abel

/-- Surjectivity modulo `p` plus a bounded `p`-primary cokernel gives integral
surjectivity. -/
theorem surj_of_bounded (s : U →+ T) (p : ℕ)
    (hmod : ∀ x, ∃ u t, x = s u + p • t)
    (r : ℕ) (hb : ∀ t, ∃ u, s u = p ^ r • t) :
    Function.Surjective s := by
  intro x
  obtain ⟨u, t, hx⟩ := lift_pow s p hmod r x
  obtain ⟨u', hu'⟩ := hb t
  exact ⟨u + u', by rw [map_add, hu', hx]⟩

/-- Scope: main theorem, bounded case. Assume `sW = Vs`, `T = sU + VT`,
`V^[n] T ⊆ pT` (nilpotence of `V` only modulo `p`), and `p^r T ⊆ range s`.
Then `s` is surjective. -/
theorem main_bounded (s : U →+ T) (V : T →+ T) (W : U →+ U)
    (hc : ∀ u, s (W u) = V (s u))
    (h : ∀ x, ∃ u y, x = s u + V y)
    (p n : ℕ) (hp : ∀ y, ∃ t, V^[n] y = p • t)
    (r : ℕ) (hb : ∀ t, ∃ u, s u = p ^ r • t) :
    Function.Surjective s :=
  surj_of_bounded s p (surj_mod_p s V W hc h p n hp) r hb

/-- Scope: main theorem, Nakayama version. Same setting as `main_bounded`, but the
boundedness hypothesis is replaced by an abstract Nakayama hypothesis `hN` on `T`:
every subgroup `N` with `N + pT = T` equals `T`. Nakayama's lemma for the lattice is
not proved here; it is this explicit hypothesis. -/
theorem surj_of_nakayama (s : U →+ T) (V : T →+ T) (W : U →+ U)
    (hc : ∀ u, s (W u) = V (s u))
    (h : ∀ x, ∃ u y, x = s u + V y)
    (p n : ℕ) (hp : ∀ y, ∃ t, V^[n] y = p • t)
    (hN : ∀ N : AddSubgroup T, (∀ x, ∃ m ∈ N, ∃ t, x = m + p • t) → N = ⊤) :
    Function.Surjective s := by
  have hmod := surj_mod_p s V W hc h p n hp
  have hN' := hN s.range (by
    intro x
    obtain ⟨u, t, hx⟩ := hmod x
    exact ⟨s u, AddMonoidHom.mem_range.mpr ⟨u, rfl⟩, t, hx⟩)
  intro x
  have hx : x ∈ s.range := by
    rw [hN']
    exact AddSubgroup.mem_top x
  exact AddMonoidHom.mem_range.mp hx

end FreeLatticeLift

#print axioms FreeLatticeLift.lift_iterate
#print axioms FreeLatticeLift.surj_mod_p
#print axioms FreeLatticeLift.main_bounded
#print axioms FreeLatticeLift.surj_of_nakayama
