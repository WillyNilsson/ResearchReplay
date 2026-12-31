module

public import Nilsson.ZariskiPolynomials

/-! If all quadratic monomials descend, so does the sum of any
polynomial with its pullback by the central sign. -/
@[expose] public section
noncomputable section
namespace Nilsson.MatrixClosure
open Module LinearMap

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

variable (R : GL K V → GL K W → Prop)
variable (hneg : ∀ u v, R u v → R (LinearEquiv.neg K * u) v)
    (pairs : ∀ f ∈ entries K V, ∀ h ∈ entries K V, f * h ∈ factors R)

def symmPart (p : GL K V → K) : GL K V → K :=
  fun u => p u + p (LinearEquiv.neg K * u)

include hneg in
theorem symm_factor {p : GL K V → K} (hp : p ∈ factors R) : symmPart p ∈ factors R := by
  obtain ⟨q,hq,e⟩ := hp
  exact ⟨_,add_mem hq hq,fun u v h => congrArg₂ (· + ·) (e u v h) (e _ _ (hneg _ _ h))⟩

include hneg in
theorem symm_odd {f p : GL K V → K} (hf : f ∈ entries K V) (hp : p ∈ factors R) :
    symmPart (f * p) ∈ factors R := by
  obtain ⟨x,l,rfl⟩ := hf
  obtain ⟨q,hq,e⟩ := hp
  refine ⟨0,zero_mem _,?_⟩
  intro u v h
  change l (u x) * p u + l ((LinearEquiv.neg K * u : GL K V) x) *
    p (LinearEquiv.neg K * u) = 0
  rw [e _ _ h,e _ _ (hneg _ _ h),mul_apply_eq_comp,LinearEquiv.neg_apply,map_neg,
    neg_mul,add_neg_cancel]

include pairs in
theorem parity_monomial {p : GL K V → K} (hp : p ∈ Submonoid.closure (entries K V)) :
    p ∈ factors R ∨ ∃ f ∈ entries K V, ∃ q ∈ factors R, p = f * q := by
  induction hp using Submonoid.closure_induction_left with
  | one => exact Or.inl (one_mem _)
  | mul_left f hf g _ ih =>
    rcases ih with h | ⟨k,hk,y,hy,rfl⟩
    · exact Or.inr ⟨f,hf,g,h,rfl⟩
    · exact Or.inl (by rw [← mul_assoc]; exact mul_mem (pairs f hf k hk) hy)

include hneg pairs in
theorem polynomial {p : GL K V → K} (hp : p ∈ poly K V) : symmPart p ∈ factors R := by
  change p ∈ (Algebra.adjoin K (entries K V)).toSubmodule at hp
  rw [Algebra.adjoin_eq_span] at hp
  induction hp using Submodule.span_induction with
  | mem p h =>
    rcases parity_monomial R pairs h with e|⟨f,hf,q,hq,rfl⟩
    · exact symm_factor R hneg e
    · exact symm_odd R hneg hf hq
  | zero =>
    have e : symmPart (0 : GL K V → K) = 0 := by ext; simp [symmPart]
    rw [e]
    exact zero_mem _
  | add p q _ _ a b =>
    have e : symmPart (p + q) = symmPart p + symmPart q := by
      ext
      simp only [symmPart,Pi.add_apply]
      exact add_add_add_comm _ _ _ _
    rw [e]
    exact add_mem a b
  | smul a p _ h =>
    have e : symmPart (a • p) = a • symmPart p := by
      ext
      simp only [symmPart,Pi.smul_apply,smul_add]
    rw [e]
    exact (factors R).smul_mem h a

end Nilsson.MatrixClosure
