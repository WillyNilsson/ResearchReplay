module

public import Nilsson.Graphs
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel

/-!
# Graph lemma in wedge coordinates

Take an arbitrary subspace of the space of wedge coefficients. Only
the quadratic part of the linear test on that subspace is specified.
-/

public section

namespace Nilsson

open Module

variable {I U H : Type*} [LinearOrder I] [Fintype I]
    [AddCommGroup U] [Module (ZMod 2) U]
    [AddCommGroup H] [Module (ZMod 2) H]

/-- Wedge basis indices. -/
abbrev WedgePairs (I : Type*) [LinearOrder I] := {p : I × I // p.1 < p.2}

private def qGraph (B : U →ₗ[ZMod 2] U →ₗ[ZMod 2] H)
    (w : WedgePairs I → ZMod 2) : (I → U) →ₗ[ZMod 2] (I → U) →ₗ[ZMod 2] H :=
  ∑ p, w p • B.compl₁₂ (LinearMap.proj p.val.1) (LinearMap.proj p.val.2)

private theorem qGraph_apply (B : U →ₗ[ZMod 2] U →ₗ[ZMod 2] H)
    (w : WedgePairs I → ZMod 2) (x y : I → U) :
    qGraph B w x y = ∑ p, w p • B (x p.val.1) (y p.val.2) := by
  simp [qGraph, LinearMap.sum_apply]

private theorem qGraph_single (B : U →ₗ[ZMod 2] U →ₗ[ZMod 2] H)
    (w : WedgePairs I → ZMod 2) (i j : I) (z u : U) :
    qGraph B w (Pi.single i z) (Pi.single j u) =
      if hij : i < j then w ⟨(i,j), hij⟩ • B z u else 0 := by
  rw [qGraph_apply]
  have zero (p : WedgePairs I) (hne : p.val ≠ (i, j)) :
      w p • B ((Pi.single i z : I → U) p.val.1) ((Pi.single j u : I → U) p.val.2) = 0 := by
    by_cases h : p.val.1 = i
    · have h' : p.val.2 ≠ j := fun he => hne (Prod.ext h he)
      simp [Pi.single_eq_of_ne h']
    · simp [Pi.single_eq_of_ne h]
  split
  · next hij =>
    rw [Finset.sum_eq_single (⟨(i,j), hij⟩ : WedgePairs I)]
    · simp
    · exact fun p _ h => zero p (fun hp => h (Subtype.ext hp))
    · simp
  · next hij =>
    apply Finset.sum_eq_zero
    intro p _
    apply zero
    intro h
    exact hij (by simpa only [h] using p.property)

private theorem qGraph_pivot (B : U →ₗ[ZMod 2] U →ₗ[ZMod 2] H)
    (w : WedgePairs I → ZMod 2) (hw : w ≠ 0)
    (A : (I → U) →ₗ[ZMod 2] H) (c : H) :
    ∃ move : U → U → I → U, ∀ x : I → U, ∃ T S : U →ₗ[ZMod 2] H, ∃ d : H, ∀ z u,
      qGraph B w (x + move z u) (x + move z u) + A (x + move z u) + c =
      B z u + T z + S u + d := by
  obtain ⟨⟨⟨i,j⟩, hij⟩, hw'⟩ := Function.ne_iff.mp hw
  change i < j at hij
  have hp : w ⟨(i,j), hij⟩ = 1 :=
    ((show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) _).resolve_left hw'
  let a := LinearMap.single (ZMod 2) (fun _ : I => U) i
  let b := LinearMap.single (ZMod 2) (fun _ : I => U) j
  let move (z u : U) := a z + b u
  let Q := qGraph B w
  have pivot (z u : U) : Q (move z u) (move z u) = B z u := by
    simp only [move, a, b, Q, LinearMap.single_apply, map_add, LinearMap.add_apply,
      qGraph_single, hij, hp, not_lt_of_ge hij.le, lt_irrefl, dite_false, dite_true,
      add_zero, zero_add, one_smul]
  refine ⟨move, fun x => ?_⟩
  let L := Q x + Q.flip x + A
  refine ⟨L.comp a, L.comp b, Q x x + A x + c, fun z u => ?_⟩
  change Q _ _ + _ + _ = _
  rw [map_add Q, LinearMap.add_apply, map_add (Q x), map_add (Q (move z u)), pivot,
    map_add A, LinearMap.comp_apply, LinearMap.comp_apply, add_assoc (B z u),
    ← map_add L]
  simp only [L, LinearMap.add_apply, LinearMap.flip_apply, move]
  abel

/-- Coordinate form of `lem:graphs` with the exact binomial exponent. The
test is defined only for the chosen coefficient subspace. The affine
remainder for each witness is completely arbitrary. -/
theorem coordinate_graph_bound [Finite U]
    (B : U →ₗ[ZMod 2] U →ₗ[ZMod 2] H)
    (hB : ∀ z u, LinearIndependent (ZMod 2) ![z,u] → B z u ≠ 0)
    (W : Submodule (ZMod 2) (WedgePairs I → ZMod 2))
    (F : (I → U) → W →ₗ[ZMod 2] H)
    (hF : ∀ w : W, ∃ A : (I → U) →ₗ[ZMod 2] H, ∃ c : H, ∀ x : I → U,
      F x w = (∑ p : WedgePairs I, w.val p • B (x p.val.1) (x p.val.2)) + A x + c) :
    Nat.card {x : I → U // ¬ Function.Injective (F x)} * 2 ^ finrank (ZMod 2) U ≤
      3 * 2 ^ (Fintype.card I).choose 2 * Nat.card (I → U) := by
  let Ω := {w : W // w ≠ 0}
  let test := fun (w : Ω) x => F x w.val
  have hc : Nat.card Ω ≤ 2 ^ (Fintype.card I).choose 2 := by
    have hc' : Nat.card Ω ≤ Nat.card (WedgePairs I → ZMod 2) :=
      Nat.card_le_card_of_injective (fun w : Ω => w.val.val)
        (fun _ _ h => Subtype.ext (Subtype.ext h))
    have hi : Nat.card (WedgePairs I) = (Fintype.card I).choose 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact Fintype.card_product_filter_lt
    rw [Nat.card_fun, hi, Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card] at hc'
    exact hc'
  have hu : Nat.card U = 2 ^ finrank (ZMod 2) U := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := U),
      Nat.card_eq_fintype_card, ZMod.card]
  have hbad : {x : I → U | ¬ Function.Injective (F x)} =
      {x : I → U | ∃ w, test w x = 0} := by
    ext x
    constructor
    · intro h
      rw [Set.mem_ofPred, injective_iff_map_eq_zero] at h
      push Not at h
      obtain ⟨w, hw, hne⟩ := h
      exact ⟨⟨w, hne⟩, hw⟩
    · rintro ⟨w, hw⟩ hinj
      exact w.property (hinj (hw.trans (map_zero (F x)).symm))
  rw [← hu]
  change Nat.card (↥{x : I → U | ¬ Function.Injective (F x)}) * _ ≤ _
  rw [hbad]
  refine le_trans (graph_union B hB test ?_)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc))
  intro w
  obtain ⟨A, c, he⟩ := hF w.val
  have hw : w.val.val ≠ 0 := fun h => w.property (Subtype.ext h)
  obtain ⟨move, hm⟩ := qGraph_pivot B w.val.val hw A c
  refine ⟨move, fun x => ?_⟩
  obtain ⟨T, S, d, ht⟩ := hm x
  refine ⟨T, S, d, fun z u => ?_⟩
  unfold test
  rw [he, ← qGraph_apply]
  exact ht z u

end Nilsson
