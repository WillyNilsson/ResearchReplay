import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# NygaardKernel

This file formalizes the abstract algebra behind the two-term quotient kernel computation
in the proof of the lemma (lines 347–374 of the source).

It works over arbitrary additive commutative groups `A` (playing `W 𝒪_X`) and `B`
(playing `W Ω¹_X`). The operators are `V0, F0` on `A`, `V1, F1` on `B`, and the
differential `d : A →+ B`.

The sheaf-theoretic input from [BLM] is isolated as explicit hypotheses:
* `F1` is injective,
* `F1 ∘ V1 = p`,
* `V0 ∘ F0 = p`,
* `F1 ∘ d ∘ V0 = d`,
* saturation: `d x ∈ pB ↔ x ∈ im F0`.

The passage to hypercohomology is not formalized here.
-/

namespace NygaardKernel

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- Key equivalence: `d (V0 x) ∈ im V1 ↔ x ∈ im F0`. -/
theorem dV_mem_imV_iff (p : ℕ) (V0 F0 : A →+ A) (V1 F1 : B →+ B) (d : A →+ B)
    (hF1 : Function.Injective F1)
    (hFV1 : ∀ y, F1 (V1 y) = p • y)
    (hFdV : ∀ x, F1 (d (V0 x)) = d x)
    (hsat : ∀ x, (∃ y, d x = p • y) ↔ ∃ z, x = F0 z) (x : A) :
    (∃ y, d (V0 x) = V1 y) ↔ ∃ z, x = F0 z := by
  constructor
  · rintro ⟨y, hy⟩
    refine (hsat x).1 ⟨y, ?_⟩
    rw [← hFdV x, hy, hFV1]
  · intro h
    obtain ⟨y, hy⟩ := (hsat x).2 h
    refine ⟨y, hF1 ?_⟩
    rw [hFdV, hFV1, hy]

/-- The numerator of the kernel of `V0 A / pV0 A → (dV0 A + V1 B)/V1 B` is exactly `pA`.
That numerator is `{a ∈ V0 A | d a ∈ V1 B}`. -/
theorem kernel_numerator_eq (p : ℕ) (V0 F0 : A →+ A) (V1 F1 : B →+ B) (d : A →+ B)
    (hF1 : Function.Injective F1)
    (hFV1 : ∀ y, F1 (V1 y) = p • y)
    (hVF0 : ∀ x, V0 (F0 x) = p • x)
    (hFdV : ∀ x, F1 (d (V0 x)) = d x)
    (hsat : ∀ x, (∃ y, d x = p • y) ↔ ∃ z, x = F0 z) (a : A) :
    ((∃ x, a = V0 x) ∧ ∃ y, d a = V1 y) ↔ ∃ w, a = p • w := by
  constructor
  · rintro ⟨⟨x, rfl⟩, h⟩
    obtain ⟨z, rfl⟩ := (dV_mem_imV_iff p V0 F0 V1 F1 d hF1 hFV1 hFdV hsat x).1 h
    exact ⟨z, hVF0 z⟩
  · rintro ⟨w, rfl⟩
    refine ⟨⟨F0 w, (hVF0 w).symm⟩, ?_⟩
    rw [← hVF0 w]
    exact (dV_mem_imV_iff p V0 F0 V1 F1 d hF1 hFV1 hFdV hsat (F0 w)).2 ⟨w, rfl⟩

/-- Multiplication by `p` as an additive endomorphism. -/
def mulP (p : ℕ) : A →+ A :=
  AddMonoidHom.mk' (fun a => p • a) (fun a b => smul_add p a b)

/-- The subgroup `pA`. -/
abbrev pA (p : ℕ) : AddSubgroup A := (mulP p : A →+ A).range

/-- The subgroup `p V0(A)` of `A`. -/
abbrev pV0A (p : ℕ) (V0 : A →+ A) : AddSubgroup A := (V0.range).map (mulP p)

/-- The subgroup `p V0(A)` viewed inside `pA`. -/
abbrev pV0A_in (p : ℕ) (V0 : A →+ A) : AddSubgroup (pA (A := A) p) :=
  (pV0A p V0).addSubgroupOf (pA p)

/-- The map `a ↦ [p a]` from `A` to `pA / pV0(A)`. -/
def toQuot (p : ℕ) (V0 : A →+ A) : A →+ (↥(pA (A := A) p) ⧸ pV0A_in p V0) :=
  (QuotientAddGroup.mk' (pV0A_in p V0)).comp (mulP p : A →+ A).rangeRestrict

theorem toQuot_surjective (p : ℕ) (V0 : A →+ A) :
    Function.Surjective (toQuot p V0) := by
  intro q
  obtain ⟨⟨b, hb⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨a, rfl⟩ := AddMonoidHom.mem_range.1 hb
  exact ⟨a, rfl⟩

/-- Coset correspondence: `[p a] = 0` in `pA / pV0(A)` iff `a ∈ V0(A)`.
This uses injectivity of multiplication by `p`. -/
theorem toQuot_eq_zero_iff (p : ℕ) (V0 : A →+ A)
    (hp : Function.Injective (fun a : A => p • a)) (a : A) :
    toQuot p V0 a = 0 ↔ a ∈ V0.range := by
  show ((⟨p • a, AddMonoidHom.mem_range.2 ⟨a, rfl⟩⟩ : pA (A := A) p) :
      ↥(pA (A := A) p) ⧸ pV0A_in p V0) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  show p • a ∈ pV0A p V0 ↔ _
  constructor
  · intro h
    obtain ⟨b, hbH, hb⟩ := AddSubgroup.mem_map.1 h
    obtain ⟨x, rfl⟩ := AddMonoidHom.mem_range.1 hbH
    exact AddMonoidHom.mem_range.2 ⟨x, hp (show p • V0 x = p • a from hb)⟩
  · intro h
    obtain ⟨x, rfl⟩ := AddMonoidHom.mem_range.1 h
    exact AddSubgroup.mem_map.2 ⟨V0 x, AddMonoidHom.mem_range.2 ⟨x, rfl⟩, rfl⟩

theorem range_eq_ker (p : ℕ) (V0 : A →+ A)
    (hp : Function.Injective (fun a : A => p • a)) :
    V0.range = (toQuot p V0).ker := by
  ext a
  rw [AddMonoidHom.mem_ker, toQuot_eq_zero_iff p V0 hp]

/-- Additive equivalence `A / V0(A) ≃+ pA / pV0(A)`, induced by `a ↦ p a`.
This assumes multiplication by `p` on `A` is injective. -/
noncomputable def quotEquiv (p : ℕ) (V0 : A →+ A)
    (hp : Function.Injective (fun a : A => p • a)) :
    (A ⧸ V0.range) ≃+ (↥(pA (A := A) p) ⧸ pV0A_in p V0) :=
  (QuotientAddGroup.quotientAddEquivOfEq (range_eq_ker p V0 hp)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (toQuot p V0) (toQuot_surjective p V0))

-- Scope: abstract key equivalence d(V0 x) ∈ im V1 ↔ x ∈ im F0
#print axioms NygaardKernel.dV_mem_imV_iff
-- Scope: kernel numerator equals pA
#print axioms NygaardKernel.kernel_numerator_eq
-- Scope: coset correspondence for a ↦ p a
#print axioms NygaardKernel.toQuot_eq_zero_iff
-- Scope: additive equivalence A / V0 A ≃+ pA / pV0 A
#print axioms NygaardKernel.quotEquiv

end NygaardKernel
