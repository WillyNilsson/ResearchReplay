module

public import Nilsson.FourMainRationalForm
public import Nilsson.FourMainRational
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Ring

/-! # Rational polarization in Proposition realize -/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain

open Module RationalForm
open scoped Classical

variable {E D F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι]

theorem continuous_form (e : Basis ι ℝ E) (J : Module.End ℝ E) :
    Continuous (Function.uncurry fun (a : ι × ι → ℝ) (v : E) => ofMatrix e a v (J v)) := by
  simp only [ofMatrix,Basis.constr_apply_fintype,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul]
  refine continuous_finsetSum _ (fun i _ => Continuous.mul ?_ ?_)
  · exact (e.coord i).continuous_of_finiteDimensional.comp continuous_snd
  refine continuous_finsetSum _ (fun j _ => Continuous.mul ?_ ?_)
  · exact (e.coord j).continuous_of_finiteDimensional.comp
      (J.continuous_of_finiteDimensional.comp continuous_snd)
  exact (continuous_apply _).comp continuous_fst

/-- Rationality means that the matrix entries relative to the chosen
rational structure are rational. No rationality of the entries of J
is required. -/
theorem rational_polarization (e : Basis ι ℝ E)
    {A : Constraints E D F} {J : Module.End ℝ E} (M : Metric A J)
    (hρ : ∀ t, rational e (A.ρ t)) (ha : ∀ t, rational e (A.a t))
    (invol : ∀ t, A.c (A.c t) = t) (hj : J ∈ Submodule.span ℝ A.generators) :
    ∃ a : ι × ι → ℚ,
      let φ := ofMatrix e fun p => (a p:ℝ)
      A.Solves φ ∧ (∀ x, φ x x = 0) ∧ (∀ x, x ≠ 0 → 0 < φ x (J x)) ∧
        (∀ x y, φ (J x) (J y) = φ x y) ∧
        (∀ x, (∀ y, φ x y = 0) → x = 0) := by
  let u (p : ι × ι) := M.ψ (e p.1) (e p.2)
  let Q (a : ι × ι → ℝ) (v : E) := ofMatrix e a v (J v)
  have he (v : E) (hv : v ≠ 0) : 0 < Q u v := by
    unfold Q u
    rw [reconstruct]
    exact M.positive v hv
  have hh (a) (t : ℝ) (v : E) : Q a (t • v) = t^2 * Q a v := by
    unfold Q
    rw [map_smul J,map_smul (ofMatrix e a),LinearMap.smul_apply,map_smul,
      smul_eq_mul,smul_eq_mul]
    ring
  obtain ⟨l,hl⟩ := approximate_positive u Q (continuous_form e J) hh he
  have h := transfer e M.ψ l M.solves hρ ha
  refine ⟨fun p => l (u p),h,?_,hl,A.invariant_span invol h J M.sq hj,?_⟩
  · intro x
    change RationalForm.cast e M.ψ l x x = 0
    have := h.1 x x
    linarith
  · intro x hx
    by_contra hn
    exact (hl x hn).ne' (hx (J x))

end Nilsson.FourMain

#print axioms Nilsson.FourMain.continuous_form
#print axioms Nilsson.FourMain.rational_polarization
