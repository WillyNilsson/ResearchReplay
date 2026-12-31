/-
  Module MQFlat — Lean 4 formalization of a self-contained component of
  W. Nilsson's section "Countably many operators and simultaneous flatness".

  Manuscript statements (mathematical form):

  (A) Testing overlaps.  Let `W` be a weighted permutation,
      `W e_γ = a_γ e_{π(γ)}`, with `‖W‖ = sup_γ |a_γ|`.  Let `F, F'` have norm at
      most `A_*`, and let `D, D'` be probabilities on `Γ` with
        `D(B) ≤ s ⇒ ‖Π_B F‖ ≤ α`  and  `D'(B) ≤ s ⇒ ‖Π_B F'‖ ≤ α`.
      If the overlap `∑_γ min(D(γ), (π_*D')(γ)) ≤ s`, then
        `|⟨F, W F'⟩| ≤ 2 A_* α ‖W‖`.
      The proof uses `B = {γ : D(γ) ≤ (π_*D')(γ)}`.

  (B) Threshold counting.  If the coefficients of `m` vectors of norm at most `1`
      are thresholded at level `δ/2`, then at most `4m/δ²` coefficients survive.

  What is formalized here:
  * `wperm π a v` is the weighted permutation on finitely supported coordinates,
    `(W v)(π γ) = a γ * v γ`.
  * `overlap_core` is the inequality in pulled-back coordinates.
  * `weighted_perm_pairing_bound` is exactly statement (A) for real coefficients
    on a finite index set `ι`.  Here `‖Π_B F‖ ≤ α` is encoded as
    `∑_{γ∈B} F γ² ≤ α²`.  The constant `K` with `|a γ| ≤ K` plays the role of
    `‖W‖`, and the overlap uses `π_*D' = D' ∘ π⁻¹`.  Nonnegativity of `D, D'`
    is assumed; normalization to total mass one is not needed.
  * `threshold_count` is the counting estimate (B):
    `card(S) · (δ/2)² ≤ ∑_{γ∈S} c_γ² ≤ m`.
  * `abs_sum_weighted_le` is a reusable weighted Cauchy–Schwarz bound.

  What remains (not formalized):
  * The dilation Lemma `flath:sparse`.  It needs operator square roots and
    infinite Hilbert sums.
  * The extension from finite index sets to arbitrary `Γ` and from real to
    complex coefficients.  Complex coefficients reduce to the real case through
    moduli `|F γ|`, `|a γ|`, `|F' γ|`.
  * The ultrafilter flatness statement.  Its exact topological input is the
    Borsuk–Ulam theorem for odd continuous maps `S^{2N+l} → ℝ^{2N+l}`.  It also
    needs a generic choice of real linear compression that is injective on
    `N`-sparse complex coordinate subspaces.  Neither is available here.
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MQFlat

open Finset

/-- Weighted Cauchy–Schwarz: `|∑ x a y| ≤ X K Y`. -/
theorem abs_sum_weighted_le {ι : Type*} (S : Finset ι) (x a y : ι → ℝ)
    (X Y K : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y) (hK : 0 ≤ K)
    (ha : ∀ γ, |a γ| ≤ K)
    (hx : ∑ γ ∈ S, x γ ^ 2 ≤ X ^ 2) (hy : ∑ γ ∈ S, y γ ^ 2 ≤ Y ^ 2) :
    |∑ γ ∈ S, x γ * a γ * y γ| ≤ X * K * Y := by
  have h1 : |∑ γ ∈ S, x γ * a γ * y γ| ≤ ∑ γ ∈ S, |x γ| * |a γ * y γ| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun γ _ => ?_)
    rw [mul_assoc, abs_mul]
  have h2 : (∑ γ ∈ S, |x γ| * |a γ * y γ|) ^ 2 ≤
      (∑ γ ∈ S, |x γ| ^ 2) * ∑ γ ∈ S, |a γ * y γ| ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq S (fun γ => |x γ|) (fun γ => |a γ * y γ|)
  have hx' : ∑ γ ∈ S, |x γ| ^ 2 ≤ X ^ 2 := by
    simpa only [sq_abs] using hx
  have h3 : ∑ γ ∈ S, |a γ * y γ| ^ 2 ≤ K ^ 2 * Y ^ 2 := by
    calc ∑ γ ∈ S, |a γ * y γ| ^ 2 ≤ ∑ γ ∈ S, K ^ 2 * y γ ^ 2 := by
          apply Finset.sum_le_sum
          intro γ _
          have hk : a γ ^ 2 ≤ K ^ 2 := by
            have e1 := ha γ
            have e2 := abs_nonneg (a γ)
            have e3 := sq_abs (a γ)
            nlinarith
          rw [sq_abs, mul_pow]
          exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)
      _ = K ^ 2 * ∑ γ ∈ S, y γ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ K ^ 2 * Y ^ 2 := mul_le_mul_of_nonneg_left hy (sq_nonneg K)
  have h4 : (∑ γ ∈ S, |x γ| * |a γ * y γ|) ^ 2 ≤ (X * K * Y) ^ 2 := by
    calc (∑ γ ∈ S, |x γ| * |a γ * y γ|) ^ 2
          ≤ (∑ γ ∈ S, |x γ| ^ 2) * ∑ γ ∈ S, |a γ * y γ| ^ 2 := h2
      _ ≤ X ^ 2 * (K ^ 2 * Y ^ 2) :=
          mul_le_mul hx' h3 (Finset.sum_nonneg (fun γ _ => sq_nonneg _)) (sq_nonneg X)
      _ = (X * K * Y) ^ 2 := by ring
  have h5 : 0 ≤ ∑ γ ∈ S, |x γ| * |a γ * y γ| :=
    Finset.sum_nonneg (fun γ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have h6 : 0 ≤ X * K * Y := mul_nonneg (mul_nonneg hX hK) hY
  have h7 : ∑ γ ∈ S, |x γ| * |a γ * y γ| ≤ X * K * Y := by
    nlinarith [h4, h5, h6]
  exact h1.trans h7

/-- Threshold counting: if every coefficient in `S` has modulus at least `δ/2`
and the total squared mass is at most `m`, then `card S · (δ/2)² ≤ m`.
That is, at most `4m/δ²` coefficients survive thresholding. -/
theorem threshold_count {ι : Type*} (S : Finset ι) (c : ι → ℝ) (δ m : ℝ)
    (hδ : 0 ≤ δ) (hmass : ∑ γ ∈ S, c γ ^ 2 ≤ m)
    (hc : ∀ γ ∈ S, δ / 2 ≤ |c γ|) :
    (S.card : ℝ) * (δ / 2) ^ 2 ≤ m := by
  have h : ∑ γ ∈ S, (δ / 2) ^ 2 ≤ ∑ γ ∈ S, c γ ^ 2 := by
    apply Finset.sum_le_sum
    intro γ hγ
    have e1 := hc γ hγ
    have e2 := abs_nonneg (c γ)
    have e3 := sq_abs (c γ)
    have e4 : 0 ≤ δ / 2 := by linarith
    nlinarith
  rw [Finset.sum_const, nsmul_eq_mul] at h
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weighted permutation `W e_γ = a_γ e_{π γ}` acting on coordinate vectors. -/
def wperm (π : Equiv.Perm ι) (a v : ι → ℝ) : ι → ℝ :=
  fun δ => a (π.symm δ) * v (π.symm δ)

/-- Overlap estimate in pulled-back coordinates (`G = F ∘ π`, `E = D ∘ π`). -/
theorem overlap_core (G H a E D' : ι → ℝ) (A K α s : ℝ)
    (hE0 : ∀ γ, 0 ≤ E γ) (hD0 : ∀ γ, 0 ≤ D' γ)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hα : 0 ≤ α)
    (ha : ∀ γ, |a γ| ≤ K)
    (hG : ∑ γ, G γ ^ 2 ≤ A ^ 2) (hH : ∑ γ, H γ ^ 2 ≤ A ^ 2)
    (hGproj : ∀ B : Finset ι, ∑ γ ∈ B, E γ ≤ s → ∑ γ ∈ B, G γ ^ 2 ≤ α ^ 2)
    (hHproj : ∀ B : Finset ι, ∑ γ ∈ B, D' γ ≤ s → ∑ γ ∈ B, H γ ^ 2 ≤ α ^ 2)
    (hov : ∑ γ, min (E γ) (D' γ) ≤ s) :
    |∑ γ, G γ * a γ * H γ| ≤ 2 * A * α * K := by
  classical
  have hmin0 : ∀ γ, 0 ≤ min (E γ) (D' γ) := fun γ => le_min (hE0 γ) (hD0 γ)
  have hS : ∑ γ ∈ univ.filter (fun γ => E γ ≤ D' γ), E γ ≤ s := by
    calc ∑ γ ∈ univ.filter (fun γ => E γ ≤ D' γ), E γ
          = ∑ γ ∈ univ.filter (fun γ => E γ ≤ D' γ), min (E γ) (D' γ) := by
            refine Finset.sum_congr rfl (fun γ hγ => ?_)
            rw [min_eq_left (Finset.mem_filter.mp hγ).2]
      _ ≤ ∑ γ, min (E γ) (D' γ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun γ _ _ => hmin0 γ)
      _ ≤ s := hov
  have hT : ∑ γ ∈ univ.filter (fun γ => ¬ E γ ≤ D' γ), D' γ ≤ s := by
    calc ∑ γ ∈ univ.filter (fun γ => ¬ E γ ≤ D' γ), D' γ
          = ∑ γ ∈ univ.filter (fun γ => ¬ E γ ≤ D' γ), min (E γ) (D' γ) := by
            refine Finset.sum_congr rfl (fun γ hγ => ?_)
            rw [min_eq_right (le_of_lt (not_le.mp (Finset.mem_filter.mp hγ).2))]
      _ ≤ ∑ γ, min (E γ) (D' γ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun γ _ _ => hmin0 γ)
      _ ≤ s := hov
  have hHS : ∑ γ ∈ univ.filter (fun γ => E γ ≤ D' γ), H γ ^ 2 ≤ A ^ 2 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)) hH
  have hGT : ∑ γ ∈ univ.filter (fun γ => ¬ E γ ≤ D' γ), G γ ^ 2 ≤ A ^ 2 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)) hG
  have b1 := abs_sum_weighted_le (univ.filter (fun γ => E γ ≤ D' γ)) G a H α A K
    hα hA hK ha (hGproj _ hS) hHS
  have b2 := abs_sum_weighted_le (univ.filter (fun γ => ¬ E γ ≤ D' γ)) G a H A α K
    hA hα hK ha hGT (hHproj _ hT)
  have hsplit : ∑ γ ∈ univ.filter (fun γ => E γ ≤ D' γ), G γ * a γ * H γ
      + ∑ γ ∈ univ.filter (fun γ => ¬ E γ ≤ D' γ), G γ * a γ * H γ
      = ∑ γ, G γ * a γ * H γ :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  rw [← hsplit]
  have c1 := abs_le.mp b1
  have c2 := abs_le.mp b2
  have he : α * K * A + A * K * α = 2 * A * α * K := by ring
  rw [abs_le]
  constructor
  · linarith [c1.1, c2.1]
  · linarith [c1.2, c2.2]

/-- Testing overlaps (manuscript statement (A), real finite-index version).
For a weighted permutation `W = wperm π a` with `|a γ| ≤ K` (so `‖W‖ ≤ K`),
`|⟨F, W F'⟩| ≤ 2 A α K`, provided the overlap of `D` and `π_* D'` is at most `s`. -/
theorem weighted_perm_pairing_bound (π : Equiv.Perm ι) (F F' a D D' : ι → ℝ)
    (A K α s : ℝ)
    (hD0 : ∀ γ, 0 ≤ D γ) (hD'0 : ∀ γ, 0 ≤ D' γ)
    (hA : 0 ≤ A) (hK : 0 ≤ K) (hα : 0 ≤ α)
    (ha : ∀ γ, |a γ| ≤ K)
    (hF : ∑ γ, F γ ^ 2 ≤ A ^ 2) (hF' : ∑ γ, F' γ ^ 2 ≤ A ^ 2)
    (hFproj : ∀ B : Finset ι, ∑ γ ∈ B, D γ ≤ s → ∑ γ ∈ B, F γ ^ 2 ≤ α ^ 2)
    (hF'proj : ∀ B : Finset ι, ∑ γ ∈ B, D' γ ≤ s → ∑ γ ∈ B, F' γ ^ 2 ≤ α ^ 2)
    (hov : ∑ γ, min (D γ) (D' (π.symm γ)) ≤ s) :
    |∑ δ, F δ * wperm π a F' δ| ≤ 2 * A * α * K := by
  have hpair : ∑ δ, F δ * wperm π a F' δ = ∑ γ, F (π γ) * a γ * F' γ := by
    calc ∑ δ, F δ * wperm π a F' δ = ∑ γ, F (π γ) * wperm π a F' (π γ) :=
          (Equiv.sum_comp π (fun δ => F δ * wperm π a F' δ)).symm
      _ = ∑ γ, F (π γ) * a γ * F' γ := by
          refine Finset.sum_congr rfl (fun γ _ => ?_)
          simp only [wperm, Equiv.symm_apply_apply]
          ring
  rw [hpair]
  have hG : ∑ γ, F (π γ) ^ 2 ≤ A ^ 2 := by
    rw [Equiv.sum_comp π (fun γ => F γ ^ 2)]
    exact hF
  have hGproj : ∀ B : Finset ι, ∑ γ ∈ B, D (π γ) ≤ s →
      ∑ γ ∈ B, F (π γ) ^ 2 ≤ α ^ 2 := by
    intro B hB
    have h1 : ∑ δ ∈ B.map π.toEmbedding, D δ ≤ s := by
      rw [Finset.sum_map]
      exact hB
    have h2 := hFproj _ h1
    rw [Finset.sum_map] at h2
    exact h2
  have hov' : ∑ γ, min (D (π γ)) (D' γ) ≤ s := by
    calc ∑ γ, min (D (π γ)) (D' γ)
          = ∑ γ, min (D (π γ)) (D' (π.symm (π γ))) := by
            simp only [Equiv.symm_apply_apply]
      _ = ∑ δ, min (D δ) (D' (π.symm δ)) :=
            Equiv.sum_comp π (fun δ => min (D δ) (D' (π.symm δ)))
      _ ≤ s := hov
  exact overlap_core (fun γ => F (π γ)) F' a (fun γ => D (π γ)) D' A K α s
    (fun γ => hD0 (π γ)) hD'0 hA hK hα ha hG hF' hGproj hF'proj hov'

end MQFlat

#print axioms MQFlat.abs_sum_weighted_le
#print axioms MQFlat.threshold_count
#print axioms MQFlat.overlap_core
#print axioms MQFlat.weighted_perm_pairing_bound
