import Bidual.Lower
import Bidual.Separable

/-!
# An affirmative answer to Baudier and Lancien, Problem 27

The source is mathlib's continuous functions on the discrete natural
numbers vanishing at infinity, with the supremum distance. The target is a
real Banach space whose continuous bidual is norm separable. The two
control conditions state precisely the bornologous and effectively proper
parts of a coarse embedding.
-/
noncomputable section
open TopologicalSpace
namespace Bidual

def Coarse {A B : Type*} [MetricSpace A] [MetricSpace B] (f : A → B) : Prop :=
  (∀ R > (0:ℝ), ∃ M > (0:ℝ), ∀ x y, dist x y ≤ R → dist (f x) (f y) ≤ M) ∧
  (∀ M > (0:ℝ), ∃ R > (0:ℝ), ∀ x y, R ≤ dist x y → M ≤ dist (f x) (f y))

lemma modulus_mono : Monotone modulus :=
  fun _ _ h => max_le_max h (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt h) (by norm_num))

lemma modulus_additive (d : ℝ) (hd : 0 ≤ d) : modulus d ≤ d + 1/64 := by
  apply max_le (by linarith)
  nlinarith [Real.sq_sqrt hd,sq_nonneg (Real.sqrt d - 1/8)]

lemma modulus_large (d : ℝ) (hd : 1/16 ≤ d) : modulus d = d := by
  apply max_eq_left
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4)]
  apply Real.sqrt_le_iff.mpr
  constructor
  · linarith
  · nlinarith

lemma uc_of_control {A B : Type*} [MetricSpace A] [MetricSpace B] (f : A → B)
    (hu : ∀ x y, dist (f x) (f y) ≤ modulus (dist x y)) : UniformContinuous f := by
  refine Metric.uniformContinuous_iff.mpr ?_
  intro ε hε
  obtain ⟨t,ht,hte⟩ := small_modulus hε
  exact ⟨t,ht,fun x y h => (hu x y).trans_lt ((modulus_mono h.le).trans_lt hte)⟩

lemma coarse_of_control {A B : Type*} [MetricSpace A] [MetricSpace B] (f : A → B)
    (hu : ∀ x y, dist (f x) (f y) ≤ modulus (dist x y))
    (hl : ∀ x y, dist x y ≤ 3 * dist (f x) (f y) + 1) : Coarse f := by
  constructor
  · intro R hR
    exact ⟨modulus R, hR.trans_le (le_max_left _ _),
      fun x y h => (hu x y).trans (modulus_mono h)⟩
  · intro M hM
    exact ⟨3*M+1,by linarith,fun x y h => by linarith [hl x y]⟩

theorem problem27 :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y),
      CompleteSpace Y ∧ SeparableSpace (StrongDual ℝ (StrongDual ℝ Y)) ∧
      ∃ f : ZeroAtInftyContinuousMap ℕ ℝ → Y, UniformContinuous f ∧ Coarse f ∧
        (∀ x y, dist x y ≤ 3 * dist (f x) (f y) + 1 ∧ dist (f x) (f y) ≤ dist x y + 1/64) ∧
        (∀ x y, Mesh x 0 → Mesh y 0 → 1 ≤ dist x y →
          dist x y ≤ 3 * dist (f x) (f y) ∧ dist (f x) (f y) ≤ dist x y) := by
  refine ⟨H,inferInstance,inferInstance,completeH,bidual_separable,embed,
    uc_of_control _ upper,coarse_of_control _ upper lower,?_,?_⟩
  · intro x y
    exact ⟨lower _ _,(upper _ _).trans (modulus_additive _ dist_nonneg)⟩
  · intro x y hx hy hd
    exact ⟨by simpa only [add_zero] using lower_mesh _ _ le_rfl hx hy,
      (upper _ _).trans_eq (modulus_large _ (by linarith))⟩

end Bidual

