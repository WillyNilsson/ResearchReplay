import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# BalanceComplement

Linear-algebra core of the modularity and nonnegativity of the weighted
discrepancy in the manuscript.

Setting:
* A single finite-dimensional ambient space `V` over a field `K`.
* Slots `ι` with a level map `d : ι → ι`. In the manuscript `d` is an
  involution swapping opposite levels. That property is recorded in the
  statements but is not needed in the proofs.
* For each slot `i` there is a specified ambient range subspace `R i`.
* For each pair of slots there is a set `A i j` of allowed linear maps.

A graded subspace `W : ι → Submodule K V` is *stable* if `W i ≤ R i` for
every slot and every allowed map `f ∈ A i j` sends `W i` into `W j`.

Hard Lefschetz is isolated as an explicit hypothesis: for the selected
slots `i` there is an allowed map `L ∈ A i (d i)` that is injective on the
ambient slot `R i`. The cohomological input from the paper is therefore
*not* formalized. It enters only through this hypothesis.
-/

namespace BalanceComplement

open Module

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Stability of a graded subspace with respect to slot ranges `R` and allowed maps `A`. -/
def IsStable (A : ι → ι → Set (V →ₗ[K] V)) (R : ι → Submodule K V)
    (W : ι → Submodule K V) : Prop :=
  (∀ i, W i ≤ R i) ∧ ∀ i j, ∀ f ∈ A i j, (W i).map f ≤ W j

/-- Sums of stable graded subspaces are stable. -/
theorem isStable_sup {A : ι → ι → Set (V →ₗ[K] V)} {R : ι → Submodule K V}
    {W W' : ι → Submodule K V} (h : IsStable A R W) (h' : IsStable A R W') :
    IsStable A R (fun i => W i ⊔ W' i) := by
  refine ⟨fun i => sup_le (h.1 i) (h'.1 i), fun i j f hf => ?_⟩
  show (W i ⊔ W' i).map f ≤ W j ⊔ W' j
  rw [Submodule.map_sup]
  exact sup_le_sup (h.2 i j f hf) (h'.2 i j f hf)

/-- Intersections of stable graded subspaces are stable. -/
theorem isStable_inf {A : ι → ι → Set (V →ₗ[K] V)} {R : ι → Submodule K V}
    {W W' : ι → Submodule K V} (h : IsStable A R W) (h' : IsStable A R W') :
    IsStable A R (fun i => W i ⊓ W' i) := by
  refine ⟨fun i => inf_le_of_left_le (h.1 i), fun i j f hf => ?_⟩
  show (W i ⊓ W' i).map f ≤ W j ⊓ W' j
  exact le_inf ((Submodule.map_mono inf_le_left).trans (h.2 i j f hf))
    ((Submodule.map_mono inf_le_right).trans (h'.2 i j f hf))

/-- Integer dimension difference `dim W (d i) - dim W i`. -/
noncomputable def dD (d : ι → ι) (W : ι → Submodule K V) (i : ι) : ℤ :=
  (finrank K (W (d i)) : ℤ) - (finrank K (W i) : ℤ)

/-- Weighted discrepancy over a finite set of selected slots. -/
noncomputable def Phi (d : ι → ι) (S : Finset ι) (w : ι → ℤ)
    (W : ι → Submodule K V) : ℤ :=
  ∑ i ∈ S, w i * dD d W i

theorem dD_eq_zero_iff (d : ι → ι) (W : ι → Submodule K V) (i : ι) :
    dD d W i = 0 ↔ finrank K (W (d i)) = finrank K (W i) := by
  unfold dD
  rw [sub_eq_zero]
  exact Nat.cast_inj

/-- An injective-on-`R` map sending `P ⊆ R` into `Q` bounds dimensions. -/
theorem finrank_le_of_injOn [FiniteDimensional K V] (P Q R : Submodule K V)
    (L : V →ₗ[K] V) (hPR : P ≤ R) (hmap : P.map L ≤ Q) (hinj : Set.InjOn L R) :
    finrank K P ≤ finrank K Q := by
  let g : P →ₗ[K] Q :=
    (L.domRestrict P).codRestrict Q (fun x => hmap (Submodule.mem_map.mpr ⟨x, x.2, rfl⟩))
  refine LinearMap.finrank_le_finrank_of_injective (f := g) ?_
  intro x y hxy
  have hL : L x = L y := congrArg Subtype.val hxy
  exact Subtype.ext (hinj (hPR x.2) (hPR y.2) hL)

-- Scope: modularity of the weighted discrepancy under sum and intersection
-- (dimension formula on every slot); arbitrary integer weights.
theorem Phi_modular [FiniteDimensional K V] (d : ι → ι) (S : Finset ι) (w : ι → ℤ)
    (W W' : ι → Submodule K V) :
    Phi d S w (fun i => W i ⊔ W' i) + Phi d S w (fun i => W i ⊓ W' i)
      = Phi d S w W + Phi d S w W' := by
  simp only [Phi]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (W i) (W' i)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (W (d i)) (W' (d i))
  have h1' : (finrank K ↥(W i ⊔ W' i) : ℤ) + (finrank K ↥(W i ⊓ W' i) : ℤ)
      = (finrank K (W i) : ℤ) + (finrank K (W' i) : ℤ) := by exact_mod_cast h1
  have h2' : (finrank K ↥(W (d i) ⊔ W' (d i)) : ℤ) + (finrank K ↥(W (d i) ⊓ W' (d i)) : ℤ)
      = (finrank K (W (d i)) : ℤ) + (finrank K (W' (d i)) : ℤ) := by exact_mod_cast h2
  simp only [dD]
  linear_combination w i * h2' - w i * h1'

theorem dD_nonneg [FiniteDimensional K V] {d : ι → ι} {A : ι → ι → Set (V →ₗ[K] V)}
    {R : ι → Submodule K V} {W : ι → Submodule K V} (hW : IsStable A R W) (i : ι)
    (L : V →ₗ[K] V) (hLA : L ∈ A i (d i)) (hinj : Set.InjOn L (R i)) :
    0 ≤ dD d W i := by
  have h := finrank_le_of_injOn (W i) (W (d i)) (R i) L (hW.1 i) (hW.2 i (d i) L hLA) hinj
  have h' : (finrank K (W i) : ℤ) ≤ (finrank K (W (d i)) : ℤ) := by exact_mod_cast h
  unfold dD
  linarith

-- Scope: nonnegativity of the weighted discrepancy for nonnegative weights,
-- assuming (Hard Lefschetz as hypothesis) an allowed map L_i ∈ A i (d i)
-- injective on the ambient slot R i for every selected slot i ∈ S.
-- The involution property of d is recorded but not used.
theorem Phi_nonneg [FiniteDimensional K V] {d : ι → ι} (_hd : Function.Involutive d)
    {A : ι → ι → Set (V →ₗ[K] V)} {R : ι → Submodule K V} (S : Finset ι)
    (hL : ∀ i ∈ S, ∃ L ∈ A i (d i), Set.InjOn L (R i))
    (w : ι → ℤ) (hw : ∀ i ∈ S, 0 ≤ w i)
    {W : ι → Submodule K V} (hW : IsStable A R W) :
    0 ≤ Phi d S w W := by
  unfold Phi
  refine Finset.sum_nonneg (fun i hi => ?_)
  obtain ⟨L, hLA, hinj⟩ := hL i hi
  exact mul_nonneg (hw i hi) (dD_nonneg hW i L hLA hinj)

-- Scope: equality criterion with strictly positive weights: the weighted
-- discrepancy vanishes iff dim W (d i) = dim W i for every selected slot.
theorem Phi_eq_zero_iff [FiniteDimensional K V] {d : ι → ι} (_hd : Function.Involutive d)
    {A : ι → ι → Set (V →ₗ[K] V)} {R : ι → Submodule K V} (S : Finset ι)
    (hL : ∀ i ∈ S, ∃ L ∈ A i (d i), Set.InjOn L (R i))
    (w : ι → ℤ) (hw : ∀ i ∈ S, 0 < w i)
    {W : ι → Submodule K V} (hW : IsStable A R W) :
    Phi d S w W = 0 ↔ ∀ i ∈ S, finrank K (W (d i)) = finrank K (W i) := by
  have hnn : ∀ i ∈ S, 0 ≤ w i * dD d W i := by
    intro i hi
    obtain ⟨L, hLA, hinj⟩ := hL i hi
    exact mul_nonneg (hw i hi).le (dD_nonneg hW i L hLA hinj)
  unfold Phi
  rw [Finset.sum_eq_zero_iff_of_nonneg hnn]
  constructor
  · intro h i hi
    rw [← dD_eq_zero_iff]
    rcases mul_eq_zero.mp (h i hi) with h0 | h0
    · exact absurd h0 (hw i hi).ne'
    · exact h0
  · intro h i hi
    rw [(dD_eq_zero_iff d W i).mpr (h i hi), mul_zero]

-- Scope: maximizers of the weighted discrepancy among stable graded
-- subspaces are closed under sum and intersection (consequence of modularity).
theorem maximizers_closed [FiniteDimensional K V] {d : ι → ι}
    {A : ι → ι → Set (V →ₗ[K] V)} {R : ι → Submodule K V} (S : Finset ι) (w : ι → ℤ)
    (M : ℤ) (hM : ∀ U : ι → Submodule K V, IsStable A R U → Phi d S w U ≤ M)
    {W W' : ι → Submodule K V} (hW : IsStable A R W) (hW' : IsStable A R W')
    (hWM : Phi d S w W = M) (hW'M : Phi d S w W' = M) :
    Phi d S w (fun i => W i ⊔ W' i) = M ∧ Phi d S w (fun i => W i ⊓ W' i) = M := by
  have hmod := Phi_modular d S w W W'
  have hs := hM _ (isStable_sup hW hW')
  have hi := hM _ (isStable_inf hW hW')
  constructor <;> linarith

end BalanceComplement

#print axioms BalanceComplement.isStable_sup
#print axioms BalanceComplement.isStable_inf
#print axioms BalanceComplement.Phi_modular
#print axioms BalanceComplement.Phi_nonneg
#print axioms BalanceComplement.Phi_eq_zero_iff
#print axioms BalanceComplement.maximizers_closed
