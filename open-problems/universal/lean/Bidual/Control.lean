import Bidual.Variation

/-!
# A common distance estimate and passage to the completion
-/
noncomputable section
open Finset
namespace Bidual

variable {x y : X} {δ γ : ℝ}

lemma variation_bound (x y : X) (hd : 0 ≤ δ) (hg : 0 ≤ γ) :
    Bound (frame x δ - frame y γ) (12 * gap x y δ γ * (16 + gap x y δ γ)) := by
  intro S hs
  obtain ⟨A,hA,hx⟩ := few_windows x
  obtain ⟨B,hB,hy⟩ := few_windows y
  let T := A ∪ B
  have hc : (T.card : ℝ) ≤ 6 := by
    exact_mod_cast (show T.card ≤ 6 from (card_union_le A B).trans (by omega))
  let V := S.filter fun e => e.p.m ∈ T
  have he : energy (frame x δ - frame y γ) S = energy (frame x δ - frame y γ) V := by
    apply energy_le_of_supported
    intro e _ hn
    have ha : ¬ 0 < window x e.p.m := fun h => hn (mem_union_left _ (hx _ h))
    have hb : ¬ 0 < window y e.p.m := fun h => hn (mem_union_right _ (hy _ h))
    simp [Jump.diff,no_window hd ha,no_window hg hb]
  rw [he]
  have hk : ∀ e ∈ V, e.p.m ∈ T := fun _ h => (mem_filter.mp h).2
  have hp := gap_nonneg x y δ γ
  unfold energy
  rw [← sum_fiberwise_of_maps_to hk]
  apply (sum_le_card_nsmul _ _ (2 * gap x y δ γ * (16 + gap x y δ γ)) ?_).trans
  · rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (by linarith)
  · intro m _
    exact one_scale x y hd hg
      (hs.mono ((filter_subset _ V).trans (filter_subset _ S)))
      (fun e he => (mem_filter.mp he).2)

def modulus (r : ℝ) := max r (Real.sqrt r / 4)

lemma modulus_nonneg (r : ℝ) : 0 ≤ modulus r :=
  le_trans (by positivity) (le_max_right _ _)

lemma variation_modulus {r : ℝ} (hr : 0 ≤ r) :
    Real.sqrt (12 * r * (16+r)) / 64 ≤ modulus r := by
  have h1 : r ≤ modulus r := le_max_left _ _
  have h2 : Real.sqrt r ≤ 4 * modulus r := by unfold modulus; linarith [le_max_right r (Real.sqrt r/4)]
  have h3 := pow_le_pow_left₀ hr h1 2
  have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  rw [Real.sq_sqrt hr] at h4
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 64)).mpr
  apply (Real.sqrt_le_iff.mpr ⟨mul_nonneg (modulus_nonneg r) (by norm_num),?_⟩)
  nlinarith [sq_nonneg (modulus r)]

lemma tests_bound (x y : X) (hd : 0 ≤ δ) (hg : 0 ≤ γ) (a : Test) :
    |read (frame x δ - frame y γ) a| ≤ modulus (gap x y δ γ) := by
  cases a with
  | point p => exact (frame_lip _ _ _ _ _).trans (le_max_left _ _)
  | pair p q hi hs => exact (pair_lip x y hd hg p q hi hs).trans (le_max_left _ _)
  | pool S hs c hc =>
    rw [read,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 64)]
    exact (div_le_div_of_nonneg_right (pool_bound (variation_bound _ _ hd hg) hs hc)
      (by norm_num : (0:ℝ) ≤ 64)).trans (variation_modulus (gap_nonneg _ _ _ _))

lemma frame_zero (hd : 0 ≤ δ) : frame 0 δ = 0 := by
  funext p
  apply le_antisymm _ (frame_nonneg _ _ _)
  by_contra! h
  have hh := frame_sign hd h
  have he : signed p.1.pos 0 p.1.i = 0 := by simp [signed]
  linarith

def realization (x : X) (δ : ℝ) (hd : 0 ≤ δ) : Ambient :=
  BoundedContinuousFunction.mkOfBound ⟨read (frame x δ),continuous_of_discreteTopology⟩
    (2 * modulus (gap x 0 δ δ)) (by
      have hh (a : Test) := tests_bound x 0 hd hd a
      simp only [frame_zero hd,sub_zero] at hh
      intro i j
      change dist (read (frame x δ) i) (read (frame x δ) j) ≤ _
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans (by linarith [hh i,hh j]))

lemma small_modulus {ε : ℝ} (hε : 0 < ε) : ∃ t > (0:ℝ), modulus t < ε := by
  let t := min (ε / 2) (ε ^ 2)
  have he : t ≤ ε ^ 2 := min_le_right _ _
  have hs : Real.sqrt t ≤ ε := (Real.sqrt_le_iff.mpr ⟨hε.le,he⟩)
  exact ⟨t,by unfold t; positivity, max_lt
    (lt_of_le_of_lt (min_le_left _ _) (by linarith)) (by linarith)⟩

lemma realize (x : X) : realization x 0 le_rfl ∈ finiteFields.topologicalClosure := by
  apply (Metric.mem_closure_iff (s := (finiteFields : Set Ambient))
    (a := realization x 0 le_rfl)).mpr
  intro ε hε
  obtain ⟨t,ht,hte⟩ := small_modulus hε
  obtain ⟨n,hn⟩ := frame_ends x ht
  refine ⟨realization x t ht.le,⟨frame x t,n,frame_valid _ ht.le,hn,fun _ => rfl⟩,
    lt_of_le_of_lt ?_ hte⟩
  apply (BoundedContinuousFunction.dist_le (modulus_nonneg _)).mpr
  intro a
  change dist (read (frame x 0) a) (read (frame x t) a) ≤ _
  rw [Real.dist_eq,← read_sub]
  have hh := tests_bound x x (le_refl 0) ht.le a
  simpa only [gap,dist_self,zero_sub,abs_neg,abs_of_pos ht,zero_add] using hh

def embed (x : X) : H := ⟨_,realize x⟩

lemma embed_vals (x : X) : vals (embed x) = frame x 0 := rfl

lemma upper (x y : X) : dist (embed x) (embed y) ≤ modulus (dist x y) := by
  rw [dist_eq_norm]
  refine norm_le (modulus_nonneg _) ?_
  intro a
  rw [vals_sub,embed_vals,embed_vals]
  simpa only [gap,sub_self,abs_zero,add_zero] using tests_bound x y (le_refl 0) (le_refl 0) a

end Bidual

