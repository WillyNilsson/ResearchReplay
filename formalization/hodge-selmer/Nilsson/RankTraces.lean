module

public import Nilsson.RankInverse

/-! Derive the rational trace property on the primitive algebra and the
identification of the complementary trace tests on total cohomology. -/
@[expose] public section
noncomputable section
namespace Nilsson.CycleRank.Strings
open Module LinearMap Finset

variable {K E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    [Module ℚ E] [IsScalarTower ℚ K E] {n : ℕ}
    (S : Strings K E n) (A : Subalgebra ℚ (End K E)) (hL : S.L ∈ A)
    {i : ℕ} (hi : i ≤ n) (hr : S.rest i ∈ A)

include hL hi hr in
theorem upper : S.unit i (n-i) 0 ∈ A := by
  rw [← S.isolate hi]
  exact A.mul_mem (A.mul_mem hr (A.pow_mem hL _)) hr

theorem bottom {f : End K (S.root i)} (hf : f ∈ S.action A hL i hi) (hr : S.rest i ∈ A) :
    S.block i 0 0 f ∈ A := by
  have he : S.block i 0 0 f = S.block i 0 (n-i) f * S.unit i (n-i) 0 := by
    ext x
    simp only [block,unit,comp_apply,mul_apply_eq_comp,S.same _ hi _ le_rfl]
  rw [he]
  exact A.mul_mem hf (S.upper A hL hi hr)

theorem top_block {f : End K (S.root i)} (hf : f ∈ S.action A hL i hi) (hr : S.rest i ∈ A) :
    S.block i (n-i) 0 f ∈ A := by
  have he : S.block i (n-i) 0 f = S.unit i (n-i) 0 * S.block i 0 0 f := by
    ext x
    simp only [block,unit,comp_apply,mul_apply_eq_comp,S.same _ hi _ (Nat.zero_le _)]
  rw [he]
  exact A.mul_mem (S.upper A hL hi hr) (S.bottom A hL hi hf hr)

variable [FiniteDimensional K E]

/-- Trace formula only for algebraic actions supported on a primitive block. -/
def RationalTrace : Prop :=
  ∀ i ≤ n, ∀ f, S.block i 0 0 f ∈ A →
    ∃ c : ℚ, algebraMap ℚ K c = trace K E (S.block i 0 0 f)

omit [CharZero K] [Module ℚ E] [IsScalarTower ℚ K E] in
theorem trace_bottom (i : ℕ) (hi : i ≤ n) (f : End K (S.root i)) :
    trace K E (S.block i 0 0 f) = trace K (S.root i) f := by
  rw [block,trace_comp_comm']
  congr 1
  ext x
  rw [comp_apply,comp_apply,S.same _ hi _ (Nat.zero_le _)]

include hr in
theorem primitive_trace (h : S.RationalTrace A) : Traced (S.action A hL i hi) := by
  intro f hf
  rw [← S.trace_bottom i hi]
  exact h i hi _ (S.bottom A hL hi hf hr)

omit [CharZero K] [Module ℚ E] [IsScalarTower ℚ K E] in
theorem trace_top (i : ℕ) (f : End K (S.root i)) (z : End K E) :
    trace K E (z * S.block i (n-i) 0 f) = trace K (S.root i) (S.acts i z * f) := by
  change trace K E ((z.comp ((S.inc i (n-i)).comp f)).comp (S.pr i 0)) = _
  rw [trace_comp_comm']
  rfl

end Nilsson.CycleRank.Strings
