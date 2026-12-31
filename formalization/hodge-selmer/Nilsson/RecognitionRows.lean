module

public import Nilsson.RecognitionScalar
public import Mathlib.RingTheory.Nilpotent.Basic

/-! A common exponent for a tuple of nilpotents. A bound for the
ground-field rows automatically controls all rows on any base change. -/
@[expose] public section
noncomputable section
namespace Nilsson.Recognition
open MvPolynomial Module

variable {K A B J : Type*} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B]
variable [Fintype J] (d : J → A)

def form : MvPolynomial J A := ∑ i, X i * C (d i)

def row (x : J → K) : A := ∑ i, algebraMap K A (x i) * d i

def Bound (K : Type*) [Field K] [Algebra K A] (n : ℕ) : Prop :=
  ∀ x : J → K, (row d x)^n = 0

theorem form_eval (x : J → K) :
    eval (algebraMap K A ∘ x) (form d) = row d x := by
  simp only [form,row,map_sum,map_mul,eval_C,eval_X,Function.comp_apply]

theorem some_bound (K : Type*) [Field K] [Algebra K A] (hd : ∀ i, IsNilpotent (d i)) :
    ∃ n : ℕ, Bound d K (n+1) := by
  have he : IsNilpotent (form d) := by
    apply isNilpotent_sum
    intro i _
    obtain ⟨n,hn⟩ := hd i
    exact ⟨n,by rw [mul_pow,← map_pow,hn,map_zero,mul_zero]⟩
  obtain ⟨n,hn⟩ := he
  refine ⟨n,fun x => ?_⟩
  rw [← form_eval,pow_succ,← map_pow,hn,map_zero,zero_mul]

theorem change_rows [Infinite K] {n : ℕ} (h : Bound d K n)
    (f : A →ₐ[K] B) (x : J → B) : (∑ i, x i * f (d i))^n = 0 := by
  have he : (form d)^n = 0 := by
    apply scalar_test (K:=K)
    intro y
    rw [map_pow,form_eval,h y]
  have e := congrArg (eval₂Hom f.toRingHom x) he
  simp only [form,map_pow,map_sum,map_mul,eval₂Hom_X',eval₂Hom_C,map_zero] at e
  exact e

theorem row_zero (h : Bound d K 1) : ∀ i, d i = 0 := by
  classical
  intro i
  have e := h (Pi.single i 1)
  simpa [row,Pi.single_apply,ite_mul] using e

end Nilsson.Recognition

