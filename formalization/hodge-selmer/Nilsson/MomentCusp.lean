module

public import Nilsson.MomentTrace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Nonvanishing of the first binary minor in the cusp

The antidiagonal Gram matrix determines a self-orthogonal coordinate
plane. A vanishing binary minor would force both z and θz into that
plane for a nonzero z. Trace interpolation then makes αz² a scalar.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Moment
open Module Algebra

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

def form (K : Type*) [Field K] {F : Type*} [Field F] [Algebra K F] (β x y : F) :=
  trace K F (β*x*y)

theorem form_symm (β x y : F) : form K β x y = form K β y x := by
  unfold form
  congr 1
  ring

theorem form_add (β x y z : F) : form K β (x+y) z = form K β x z + form K β y z := by
  simp only [form, mul_add, add_mul, map_add]

theorem form_smul (c : K) (β x y : F) : form K β (c • x) y = c * form K β x y := by
  simp only [form, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul]

/-- The basis realizes the antidiagonal form D from the manuscript. -/
def Frame (β : F) (e : Basis (Fin 4) K F) : Prop :=
  ∀ i j : Fin 4, form K β (e i) (e j) = if i.val+j.val = 3 then 1 else 0

def Null (β : F) (e : Basis (Fin 4) K F) (z : F) : Prop :=
  form K β z (e 0) = 0 ∧ form K β z (e 1) = 0

variable {β : F} {e : Basis (Fin 4) K F}

theorem Frame.null (he : Frame β e) (s t : K) : Null β e (s • e 0 + t • e 1) := by
  unfold Frame at he
  simp [Null,form_add,form_smul,he]

theorem Frame.decompose (he : Frame β e) {z : F} (hz : Null β e z) :
    z = (e.repr z 0) • e 0 + (e.repr z 1) • e 1 := by
  have H := e.sum_repr z
  rw [Fin.sum_univ_four] at H
  have h₀ := congrArg (fun w => form K β w (e 0)) H
  have h₁ := congrArg (fun w => form K β w (e 1)) H
  unfold Frame at he
  simp [form_add,form_smul,he,hz.1,hz.2] at h₀ h₁
  rw [h₀,h₁,zero_smul,zero_smul,add_zero,add_zero] at H
  exact H.symm

theorem Frame.orthogonal (he : Frame β e) {x y : F} (hx : Null β e x) (hy : Null β e y) :
    form K β x y = 0 := by
  rw [he.decompose hx,form_add,form_smul,form_smul,form_symm β (e 0),
    form_symm β (e 1),hy.1,hy.2]
  ring

private theorem singular_binary {a b c : K} (h : b^2 - a*c = 0) :
    ∃ s t : K, (s ≠ 0 ∨ t ≠ 0) ∧ s*a+t*b = 0 ∧ s*b+t*c = 0 := by
  by_cases ha : a = 0
  · have hb : b = 0 := by
      rw [ha,zero_mul,sub_zero] at h
      exact sq_eq_zero_iff.mp h
    exact ⟨1,0,by simp [ha,hb]⟩
  exact ⟨b,-a,Or.inr (neg_ne_zero.mpr ha),by ring,by
    rw [← sq,neg_mul,← sub_eq_add_neg]
    exact h⟩

theorem Frame.radical (he : Frame β e) (θ : F)
    (h : form K (β*θ) (e 0) (e 1) ^ 2 -
      form K (β*θ) (e 0) (e 0) * form K (β*θ) (e 1) (e 1) = 0) :
    ∃ z : F, z ≠ 0 ∧ Null β e z ∧ Null β e (θ*z) := by
  obtain ⟨s,t,hst,h₀,h₁⟩ := singular_binary h
  refine ⟨s • e 0 + t • e 1, ?_, he.null s t, ?_⟩
  · intro hz
    have H := congrArg e.repr hz
    rw [map_add,map_smul,map_smul,map_zero e.repr] at H
    rcases hst with hs | ht
    · exact hs (by simpa [Basis.repr_self_apply] using DFunLike.congr_fun H 0)
    · exact ht (by simpa [Basis.repr_self_apply] using DFunLike.congr_fun H 1)
  have ht (w v : F) : form K β (θ*w) v = form K (β*θ) w v := by
    rw [form,form,mul_assoc β θ w]
  unfold Null
  rw [ht,ht,form_add,form_add,form_smul,form_smul,form_smul,form_smul,
    form_symm (β*θ) (e 1) (e 0)]
  exact ⟨h₀,h₁⟩


variable [FiniteDimensional K F] [Algebra.IsSeparable K F]

/-- Signed entries of B = −DT in the antidiagonal basis e, where
T acts as multiplication by the power-basis generator θ. -/
def entry (b : PowerBasis K F) (α : F) (e : Basis (Fin 4) K F) (i j : Fin 4) :=
  -form K (α / slope b * b.gen) (e i) (e j)

/-- In the field case, a zero binary minor forces the trivial class in
Fˣ/(Kˣ Fˣ²). No hypotheses on the size of the reduction parameters are needed. -/
theorem cusp_scalar (b : PowerBasis K F) (hb : b.dim = 4) (α : F)
    (he : Frame (α / slope b) e)
    (h : entry b α e 0 1 ^ 2 - entry b α e 0 0 * entry b α e 1 1 = 0) :
    ∃ (c : K) (w : F), α = algebraMap K F c * w^2 := by
  simp only [entry, neg_sq, neg_mul_neg] at h
  obtain ⟨z,hz,h₁,h₂⟩ := he.radical b.gen h
  have H : ∀ i : ℕ, i + 1 < b.dim →
      trace K F (α*z^2 / slope b * b.gen^i) = 0 := by
    intro i hi
    rw [hb] at hi
    have hu : i ≤ 2 := by omega
    interval_cases i
    · refine Eq.trans ?_ (he.orthogonal h₁ h₁)
      rw [form]
      congr 1
      ring
    · refine Eq.trans ?_ (he.orthogonal h₁ h₂)
      rw [form]
      congr 1
      ring
    · refine Eq.trans ?_ (he.orthogonal h₂ h₂)
      rw [form]
      congr 1
      ring
  obtain ⟨c,hc⟩ := (trace_interpolation b (α*z^2)).mp H
  exact ⟨c,z⁻¹,by rw [← hc, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ hz)]⟩

/-- Non-distinguished classes therefore have nonzero minor. -/
theorem cusp_minor_ne_zero (b : PowerBasis K F) (hb : b.dim = 4) (α : F)
    (he : Frame (α / slope b) e)
    (ha : ∀ (c : K) (w : F), α ≠ algebraMap K F c * w^2) :
    entry b α e 0 1 ^ 2 - entry b α e 0 0 * entry b α e 1 1 ≠ 0 := by
  intro h
  obtain ⟨c,w,hcw⟩ := cusp_scalar b hb α he h
  exact ha c w hcw

end Nilsson.Moment
end
