import Embeddings.Cross
import Embeddings.Tails

/-!
# The two-scale argument for ℓ¹ sums

First find one finite set carrying almost all of the scalar block-norm mass
at one fixed resolution. The cross-resolution estimate keeps that set valid
at every finer resolution. Each of the finitely many remaining coordinates
may now use its own modulus and constants.
-/
noncomputable section
open Filter Topology
namespace Coarse

variable {I : Type*} {E : I → Type*} [∀ i, NormedAddCommGroup (E i)]
    {f : B → lp E 1}

lemma tight (hf : UniformContinuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset I, ∀ᶠ n in (atTop : Filter ℕ),
      ∀ᶠ x in law n, tail F (f (point x)) < 3 * ε := by
  obtain ⟨N, hN⟩ := cross (weights_uc.comp hf) hε
  obtain ⟨x, hx⟩ := (hN N le_rfl N le_rfl).exists
  obtain ⟨F, hF⟩ := finite_tail (f (point x)) hε
  refine ⟨F, eventually_atTop.2 ⟨N, fun n hn => ?_⟩⟩
  obtain ⟨z, hz, hz'⟩ := (hx.and (hN N le_rfl n hn)).exists
  filter_upwards [hz'] with y hy
  simp only [Function.comp_apply] at hz hy
  linarith [tail_transfer F (f (point x)) (f (point z)),
    tail_transfer F (f (point z)) (f (point y))]

lemma head (h : ∀ i, Concentrates (fun x => f x i)) (F : Finset I)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in (atTop : Filter ℕ), ∀ᶠ x in law n, ∀ᶠ y in law n,
      ∑ i ∈ F, ‖f (point x) i - f (point y) i‖ < ε := by
  classical
  induction F using Finset.induction_on generalizing ε with
  | empty =>
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => by simpa
  | @insert i F hi ih =>
    filter_upwards [h i (ε/2) (by positivity), ih (ε/2) (by positivity)] with n hn hn'
    filter_upwards [hn, hn'] with x hx hx'
    filter_upwards [hx, hx'] with y hy hy'
    rw [Finset.sum_insert hi]
    linarith

lemma concentrates_sum (hf : UniformContinuous f)
    (h : ∀ i, Concentrates (fun x => f x i)) : Concentrates f := by
  intro ε hε
  obtain ⟨F, hF⟩ := tight hf (show 0 < ε / 8 by positivity)
  filter_upwards [hF, head h F (ε/8) (by positivity)] with n hn hn'
  filter_upwards [hn, hn'] with x hx hx'
  filter_upwards [hn, hx'] with y hy hy'
  have ht := tail_sub F (f (point x)) (f (point y))
  simp only [tail, lp.coeFn_sub, Pi.sub_apply] at ht hx hy
  linarith

lemma concentrates_pullback {Y Z : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    {f : B → Y} {g : Y → Z} {C : ℝ} (hC : 0 < C)
    (hg : ∀ x y, ‖x - y‖ ≤ C * ‖g x - g y‖)
    (h : Concentrates (g ∘ f)) : Concentrates f := by
  intro ε hε
  filter_upwards [h (ε/C) (by positivity)] with n hn
  filter_upwards [hn] with x hx
  filter_upwards [hx] with y hy
  exact (hg _ _).trans_lt ((lt_div_iff₀' hC).mp hy)

/-- If every summand admits a bi-Lipschitz embedding into a scalar ℓ¹ space,
then the diameter of the closed unit ball cannot be separated by any uniformly
continuous map into the sum. -/
theorem sum_collapse {J : Type*} (hf : UniformContinuous f)
    (g : ∀ i, E i → One J) (hu : ∀ i, UniformContinuous (g i))
    (hl : ∀ i, ∃ C : ℝ, 0 < C ∧ ∀ x y, ‖x - y‖ ≤ C * ‖g i x - g i y‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x y : B, dist x y = 2 ∧ dist (f x) (f y) < ε := by
  apply diameter_collapse _ hε
  apply concentrates_sum hf
  intro i
  obtain ⟨C,hC,hg⟩ := hl i
  apply concentrates_pullback hC hg
  exact concentrates_one ((hu i).comp ((coord_uc i).comp hf))

end Coarse
