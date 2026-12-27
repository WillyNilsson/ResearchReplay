import LpO.Mazur

/-!
# Expectations on finite probability spaces
-/
noncomputable section
open Finset
namespace LpO

def av {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (Fintype.card A : ℝ)⁻¹ * ∑ a, f a

namespace av
variable {A : Type*} [Fintype A]

theorem mono {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : av f ≤ av g :=
  mul_le_mul_of_nonneg_left (sum_le_sum (fun a _ ↦ h a)) (by positivity)

theorem nonneg {f : A → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ av f :=
  mul_nonneg (by positivity) (sum_nonneg fun a _ ↦ h a)

@[simp] theorem const [Nonempty A] (c : ℝ) : av (fun _ : A ↦ c) = c := by
  have hc : (Fintype.card A : ℝ) ≠ 0 := by positivity
  simp [av,hc]

theorem le [Nonempty A] {f : A → ℝ} {c : ℝ} (h : ∀ a, f a ≤ c) : av f ≤ c :=
  (mono h).trans (const c).le

theorem add (f g : A → ℝ) : av (fun a ↦ f a + g a) = av f + av g := by
  simp [av,sum_add_distrib,mul_add]

theorem sub (f g : A → ℝ) : av (fun a ↦ f a - g a) = av f - av g := by
  simp [av,sum_sub_distrib,mul_sub]

theorem left (r : ℝ) (f : A → ℝ) : av (fun a ↦ r * f a) = r * av f := by
  simp only [av,← Finset.mul_sum]
  ring

theorem right (r : ℝ) (f : A → ℝ) : av (fun a ↦ f a * r) = av f * r := by
  simp only [av,← Finset.sum_mul]
  ring

theorem sum {J : Type*} (s : Finset J) (f : J → A → ℝ) :
    av (fun a ↦ ∑ i ∈ s, f i a) = ∑ i ∈ s, av (f i) := by
  simp only [av,← Finset.mul_sum]
  rw [Finset.sum_comm]

theorem perm (e : Equiv.Perm A) (f : A → ℝ) :
    av (fun a ↦ f (e a)) = av f :=
  congrArg ((Fintype.card A : ℝ)⁻¹ * ·) (Equiv.sum_comp e f)

theorem abs (f : A → ℝ) : |av f| ≤ av (fun a ↦ |f a|) := by
  rw [av,av,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (Fintype.card A : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)

theorem jensen [Nonempty A] {p : ℝ} (hp : 1 ≤ p) {f : A → ℝ} (hf : ∀ a, 0 ≤ f a) :
    (av f)^p ≤ av (fun a ↦ (f a)^p) := by
  have hc : (Fintype.card A : ℝ) ≠ 0 := by positivity
  simpa only [smul_eq_mul,← Finset.mul_sum,av] using
    (convexOn_rpow hp).map_sum_le (t := univ) (p := f)
      (w := fun _ ↦ (Fintype.card A : ℝ)⁻¹)
      (fun _ _ ↦ by positivity) (by simp [hc]) (fun a _ ↦ hf a)

theorem moment [Nonempty A] {p : ℝ} (hp : 1 ≤ p) (f : A → ℝ) :
    |av f|^p ≤ av (fun a ↦ |f a|^p) :=
  (Real.rpow_le_rpow (abs_nonneg _) (abs f) (by linarith)).trans
    (jensen hp (fun _ ↦ abs_nonneg _))

end av

end LpO
