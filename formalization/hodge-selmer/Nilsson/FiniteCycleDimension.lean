module

public import Nilsson.FiniteCycleSkew
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Data.Finset.Prod

/-! # The dimension of a full classical Lie algebra by independent entries -/

@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle

open Module Finset
open scoped Classical

variable {K E I : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    [Fintype I] [LinearOrder I]

namespace Pairing

variable (P : Pairing K E) (b : Basis I K E)

def entries : End K E →ₗ[K] (I × I → K) where
  toFun := fun T ij => P.B (T (b ij.1)) (b ij.2)
  map_add' := by intro x y; ext; simp
  map_smul' := by intro a x; ext; simp

omit [CharZero K] [Fintype I] [LinearOrder I] in
theorem injective (nondeg : Function.Injective P.B) :
    Function.Injective (P.entries b) := by
  intro T U he
  apply b.ext
  intro i
  apply nondeg
  apply b.ext
  intro j
  exact congrFun he (i,j)

omit [CharZero K] [LinearOrder I] in
theorem onto [FiniteDimensional K E] (nondeg : Function.Injective P.B) :
    Function.Surjective (P.entries b) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp (P.injective b nondeg)
  rw [Module.finrank_pi,Module.finrank_linearMap,Fintype.card_prod,finrank_eq_card_basis b]

omit [CharZero K] [Fintype I] [LinearOrder I] in
theorem skew_iff (T : End K E) : P.Skew T ↔
    ∀ i j, P.entries b T (i,j) = -P.ε * P.entries b T (j,i) := by
  constructor
  · intro h i j
    change P.B (T (b i)) (b j) = -P.ε * P.B (T (b j)) (b i)
    rw [h,P.swap (b i),neg_mul]
  intro h
  have he : P.B.comp T = -P.B.compl₂ T := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    change P.B (T (b i)) (b j) = -P.B (b i) (T (b j))
    rw [P.swap (b i),← neg_mul]
    exact h i j
  intro x y
  exact LinearMap.congr_fun (LinearMap.congr_fun he x) y

abbrev Upper (I : Type*) [LinearOrder I] :=
  {p : I × I // p.1 < p.2 ∨ p.1 = p.2 ∧ P.ε = -1}


def complete (x : P.Upper I → K) (z : I × I) : K :=
  if h : z.1 < z.2 ∨ z.1 = z.2 ∧ P.ε = -1 then x ⟨z,h⟩
  else if h : z.2 < z.1 then -P.ε * x ⟨z.swap,Or.inl h⟩ else 0

omit [CharZero K] [Fintype I] in
theorem complete_swap (x : P.Upper I → K) (i j : I) :
    P.complete x (i,j) = -P.ε * P.complete x (j,i) := by
  rcases lt_trichotomy i j with h|rfl|h
  · simp [complete,h,not_lt.mpr h.le,h.ne.symm,
      ← mul_assoc,P.sign]
  · by_cases he : P.ε = -1 <;> simp [complete,he]
  · simp [complete,h,not_lt.mpr h.le,h.ne.symm]

omit [CharZero K] [Fintype I] in
theorem unique (x y : I × I → K)
    (hx : ∀ i j, x (i,j) = -P.ε * x (j,i))
    (hy : ∀ i j, y (i,j) = -P.ε * y (j,i))
    (h : ∀ p : P.Upper I, x p.val = y p.val) : x = y := by
  have hz (u : K) (hu : u = -P.ε * u) (he : P.ε ≠ -1) : u = 0 := by
    by_contra hn
    have hh := mul_right_cancel₀ hn ((one_mul u).trans hu)
    exact he (by rw [hh]; simp)
  funext ⟨i,j⟩
  rcases lt_trichotomy i j with hi|rfl|hi
  · exact h ⟨(i,j),Or.inl hi⟩
  · by_cases he : P.ε = -1
    · exact h ⟨(i,i),Or.inr ⟨rfl,he⟩⟩
    rw [hz _ (hx i i) he,hz _ (hy i i) he]
  · rw [hx,hy,h ⟨(j,i),Or.inl hi⟩]

include b in
omit [CharZero K] in
theorem rank [FiniteDimensional K E] (nondeg : Function.Injective P.B)
    (L : Submodule K (End K E)) (full : ∀ T, T ∈ L ↔ P.Skew T) :
    finrank K L = Fintype.card (P.Upper I) := by
  let f : L →ₗ[K] (P.Upper I → K) := LinearMap.pi fun p =>
    (LinearMap.proj p.val).comp ((P.entries b).comp L.subtype)
  have he : Function.Bijective f := by
    constructor
    · intro T U hh
      apply Subtype.ext
      apply P.injective b nondeg
      exact P.unique _ _ ((P.skew_iff b _).mp ((full _).mp T.property))
        ((P.skew_iff b _).mp ((full _).mp U.property)) (congrFun hh)
    intro x
    obtain ⟨T,hT⟩ := P.onto b nondeg (P.complete x)
    have ht : T ∈ L := by
      rw [full,P.skew_iff b,hT]
      exact P.complete_swap x
    refine ⟨⟨T,ht⟩,?_⟩
    funext p
    change P.entries b T p.val = x p
    rw [hT,complete,dite_eq_left p.property]
  rw [(LinearEquiv.ofBijective f he).finrank_eq,Module.finrank_pi]

end Pairing
end Nilsson.FiniteCycle

#print axioms Nilsson.FiniteCycle.Pairing.rank
