module

public import Nilsson.FourMainMetric
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Nilsson.FourMainRational

/-! # Rational equations for the polarization in a fixed basis -/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain.RationalForm

open Module Finset
open scoped Classical

variable {E D F ι : Type*} [AddCommGroup E] [Module ℝ E] (e : Basis ι ℝ E)

abbrev Form (E : Type*) [AddCommGroup E] [Module ℝ E] := E →ₗ[ℝ] E →ₗ[ℝ] ℝ

def ofMatrix (a : ι × ι → ℝ) : Form E :=
  e.constr ℝ fun i => e.constr ℝ fun j => a (i,j)

@[simp] theorem entry (a : ι × ι → ℝ) (i j : ι) :
    ofMatrix e a (e i) (e j) = a (i,j) := by simp [ofMatrix]

theorem reconstruct (ψ : Form E) : ofMatrix e (fun x => ψ (e x.1) (e x.2)) = ψ :=
  e.ext fun i => e.ext fun j => entry e _ i j

def rational (a : Module.End ℝ E) [Fintype ι] :=
  ∀ i, ∃ t : ι → ℚ, a (e i) = ∑ j, (t j:ℝ) • e j

def cast (ψ : Form E) (l : ℝ →ₗ[ℚ] ℚ) : Form E :=
  ofMatrix e fun x => (l (ψ (e x.1) (e x.2)) : ℝ)

theorem scalar (l : ℝ →ₗ[ℚ] ℚ) (a : ℚ) (x : ℝ) :
    (l ((a:ℝ)*x) : ℝ) = (a:ℝ) * (l x : ℝ) := by simp [← Rat.smul_def]

variable [Fintype ι] (ψ : Form E) (l : ℝ →ₗ[ℚ] ℚ)

theorem left {f : Module.End ℝ E} (h : rational e f) (i j : ι) :
    cast e ψ l (f (e i)) (e j) = (l (ψ (f (e i)) (e j)) : ℝ) := by
  obtain ⟨a,ha⟩ := h i
  simp [ha,cast,map_sum,LinearMap.sum_apply,scalar]

theorem right {f : Module.End ℝ E} (h : rational e f) (i j : ι) :
    cast e ψ l (e i) (f (e j)) = (l (ψ (e i) (f (e j))) : ℝ) := by
  obtain ⟨a,ha⟩ := h j
  simp [ha,cast,map_sum,scalar]

theorem transfer {A : Constraints E D F} (h : A.Solves ψ)
    (hρ : ∀ t, rational e (A.ρ t)) (ha : ∀ t, rational e (A.a t)) :
    A.Solves (cast e ψ l) := by
  let φ := cast e ψ l
  refine ⟨?_,?_,?_⟩
  · have he : φ = -φ.flip := by
      apply e.ext
      intro i
      apply e.ext
      intro j
      change cast e ψ l (e i) (e j) = -cast e ψ l (e j) (e i)
      simp only [cast,entry,h.1 (e i) (e j),map_neg,Rat.cast_neg]
    exact fun x y => LinearMap.congr_fun (LinearMap.congr_fun he x) y
  · intro t
    have he : φ.comp (A.ρ t) = (φ.flip.comp (-A.ρ t)).flip := by
      apply e.ext
      intro i
      apply e.ext
      intro j
      change φ (A.ρ t (e i)) (e j) = φ (e i) (-A.ρ t (e j))
      unfold φ
      rw [left _ _ _ (hρ t),map_neg,right _ _ _ (hρ t),h.2.1,map_neg,map_neg,Rat.cast_neg]
    exact fun x y => LinearMap.congr_fun (LinearMap.congr_fun he x) y
  · intro t
    have he : φ.comp (A.a t) = (φ.flip.comp (A.a (A.c t))).flip := by
      apply e.ext
      intro i
      apply e.ext
      intro j
      change φ (A.a t (e i)) (e j) = φ (e i) (A.a (A.c t) (e j))
      unfold φ
      rw [left _ _ _ (ha t),right _ _ _ (ha _),h.2.2]
    exact fun x y => LinearMap.congr_fun (LinearMap.congr_fun he x) y

end Nilsson.FourMain.RationalForm

#print axioms Nilsson.FourMain.RationalForm.transfer
