module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-! # The two extreme lines in the fundamental representations -/

@[expose] public section
noncomputable section
namespace Nilsson.Effective

open Module exteriorPower
open scoped TensorProduct

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

structure Lines (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (d : ℕ) where
  act : K → K → V →ₗ[K] V
  high : V
  low : V
  hi : high ≠ 0
  lo : low ≠ 0
  hol : ∀ a b, act a b high = a^d • high
  anti : ∀ a b, act a b low = b^d • low

namespace Lines

theorem pure_ne {x : V} {y : W} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ⊗ₜ[K] y ≠ 0 := by
  have hn := mt (Module.forall_dual_apply_eq_zero_iff K x).mp hx
  obtain ⟨f,hf⟩ := not_forall.mp hn
  intro h
  have hh := congrArg (TensorProduct.map f (LinearMap.id : W →ₗ[K] W)) h
  rw [TensorProduct.map_tmul,LinearMap.id_apply,map_zero] at hh
  have he := congrArg (TensorProduct.lid K W) hh
  rw [TensorProduct.lid_tmul,map_zero] at he
  exact smul_ne_zero hf hy he

def tensor {d e : ℕ} (X : Lines K V d) (Y : Lines K W e) : Lines K (V ⊗[K] W) (d+e) where
  act a b := TensorProduct.map (X.act a b) (Y.act a b)
  high := X.high ⊗ₜ[K] Y.high
  low := X.low ⊗ₜ[K] Y.low
  hi := pure_ne X.hi Y.hi
  lo := pure_ne X.lo Y.lo
  hol := by
    intro a b
    rw [TensorProduct.map_tmul,X.hol,Y.hol,← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul,smul_smul,pow_add]
  anti := by
    intro a b
    rw [TensorProduct.map_tmul,X.anti,Y.anti,← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul,smul_smul,pow_add]

variable {n k p : ℕ}

def first (h : k ≤ n) : Fin k ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun i => (⟨i.val,by omega⟩ : Fin n))
    (fun _ _ he => he)

def last (h : k ≤ n) : Fin k ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun i => (⟨n-k+i.val,by omega⟩ : Fin n))
    (fun _ _ he => Nat.add_lt_add_left he _)

/-- Increasing lists of basis vectors have nonzero exterior product. -/
theorem wedge_ne (b : Basis (Fin n) K V) (u : Fin k ↪o Fin n) :
    ιMulti K k (b ∘ u) ≠ 0 := by
  have h := (ιMulti_family_linearIndependent_ofBasis K k b).ne_zero
    (Set.powersetCard.ofFinEmbEquiv u)
  simpa only [ιMulti_family,Equiv.symm_apply_apply] using h

theorem wedge_type (b : Basis (Fin n) K V) (u : Fin k ↪o Fin n)
    (f : V →ₗ[K] V) (a : K) (h : ∀ i, f (b (u i)) = a • b (u i)) :
    exteriorPower.map k f (ιMulti K k (b ∘ u)) = a^k • ιMulti K k (b ∘ u) := by
  rw [map_apply_ιMulti,show (⇑f ∘ (⇑b ∘ u)) = (fun i => a • (⇑b ∘ u) i) from funext h,
    AlternatingMap.map_smul_univ]
  simp

/-- An adapted standard component, split after the first p entries. -/
structure Standard (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (n p : ℕ) where
  b : Basis (Fin n) K V
  act : K → K → V →ₗ[K] V
  adapted : ∀ a c i, act a c (b i) = (if i.val < p then a else c) • b i

namespace Standard

variable (D : Standard K V n p)

def wedge (hp : k ≤ p) (hq : k+p ≤ n) : Lines K (⋀[K]^k V) k where
  act a c := exteriorPower.map k (D.act a c)
  high := ιMulti K k (D.b ∘ first (by omega))
  low := ιMulti K k (D.b ∘ last (by omega))
  hi := wedge_ne _ _
  lo := wedge_ne _ _
  hol := by
    intro a c
    apply wedge_type
    intro i
    rw [D.adapted,ite_eq_left (show (first (k:=k) (n:=n) (by omega) i).val < p from
      lt_of_lt_of_le i.isLt hp)]
  anti := by
    intro a c
    apply wedge_type
    intro i
    rw [D.adapted,ite_eq_right (show ¬ (last (k:=k) (n:=n) (by omega) i).val < p from by
      change ¬ n-k+i.val < p; omega)]

/-- On the opposite component the chosen action is dual to the
standard component with the two eigenvalues interchanged. -/
theorem opposite_type (a c : K) (i : Fin n) :
    (D.act c a).dualMap (D.b.dualBasis i) =
      (if i.val < p then c else a) • D.b.dualBasis i := by
  apply D.b.ext
  intro j
  change D.b.dualBasis i (D.act c a (D.b j)) = _
  rw [D.adapted,map_smul,LinearMap.smul_apply]
  by_cases h : j = i
  · subst j; rfl
  simp [Ne.symm h]

def opposite (hp : k ≤ p) (hq : k+p ≤ n) : Lines K (⋀[K]^k (Dual K V)) k where
  act a c := exteriorPower.map k (D.act c a).dualMap
  high := ιMulti K k (D.b.dualBasis ∘ last (by omega))
  low := ιMulti K k (D.b.dualBasis ∘ first (by omega))
  hi := wedge_ne _ _
  lo := wedge_ne _ _
  hol := by
    intro a c
    apply wedge_type
    intro i
    rw [D.opposite_type,ite_eq_right (show ¬ (last (k:=k) (n:=n) (by omega) i).val < p from by
      change ¬ n-k+i.val < p; omega)]
  anti := by
    intro a c
    apply wedge_type
    intro i
    rw [D.opposite_type,ite_eq_left (show (first (k:=k) (n:=n) (by omega) i).val < p from
      lt_of_lt_of_le i.isLt hp)]

end Standard
end Lines
end Nilsson.Effective

#print axioms Nilsson.Effective.Lines.tensor
#print axioms Nilsson.Effective.Lines.Standard.wedge
#print axioms Nilsson.Effective.Lines.Standard.opposite
