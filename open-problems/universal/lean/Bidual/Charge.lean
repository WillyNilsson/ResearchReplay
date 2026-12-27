import Bidual.Scalars

/-!
# Summing all squared measurements at one resolution
-/
noncomputable section
open Finset
namespace Bidual.Exact

def capital (x y : X) (M t : ℕ) : ℝ :=
  8 * (stock x M t + stock y M t) + if t = 0 then 64 else 0

lemma capital_nn (x y : X) (M t : ℕ) : 0 ≤ capital x y M t := by
  have hx := (stock_bound x M t).1
  have hy := (stock_bound y M t).1
  unfold capital
  split <;> linarith

lemma capital_le (x y : X) (M t : ℕ) : capital x y M t ≤ 192 := by
  have hx := (stock_bound x M t).2
  have hy := (stock_bound y M t).2
  unfold capital
  split <;> linarith

lemma capital_anti (x y : X) (M : ℕ) : Antitone (capital x y M) := by
  intro i j h
  have hx := stock_anti x M h
  have hy := stock_anti y M h
  unfold capital
  split_ifs <;> first | omega | linarith

variable {δ γ : ℝ}

lemma sq_diff (k : ℕ) (x y : X) (hd : 0 ≤ δ) (hg : 0 ≤ γ) (e : Jump) :
    e.diff (part k x δ - part k y γ) ^ 2 ≤
    (capital x y e.p.m e.a - capital x y e.p.m e.b) * (rate (gap x y δ γ) / radius k)^2 := by
  have hk := radius_pos k
  have hb : e.b ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) e.ab).ne'
  have hx := stock_anti x e.p.m e.ab.le
  have hy := stock_anti y e.p.m e.ab.le
  by_cases ha : e.a = 0
  · have hc : 64 ≤ capital x y e.p.m e.a - capital x y e.p.m e.b := by
      unfold capital
      rw [if_pos ha,if_neg hb]
      linarith
    apply le_trans _ (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
    rw [Jump.diff, Jump.wt,if_pos ha,one_mul,ha,
      ((part_valid _ x hd).sub (part_valid _ y hg)).zero,sub_zero,Pi.sub_apply]
    have hi := pow_le_pow_left₀ (abs_nonneg _) (point_rate k x y δ γ (e.p,e.b)) 2
    rw [sq_abs,mul_div_assoc,mul_pow] at hi
    exact hi.trans (by norm_num)
  let d := gap x y δ γ
  let c := (stock x e.p.m e.a - stock x e.p.m e.b) +
    (stock y e.p.m e.a - stock y e.p.m e.b)
  have hc : 0 ≤ c := add_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  have he : capital x y e.p.m e.a - capital x y e.p.m e.b = 8*c := by
    unfold capital c
    rw [if_neg ha,if_neg hb]
    ring
  have hd' := gap_nonneg x y δ γ
  have h1 : |e.diff (part k x δ - part k y γ)| ≤ 4 * radius k * d := by
    rw [Jump.diff,abs_mul,abs_of_pos e.wt_pos]
    apply (mul_le_of_le_one_left (abs_nonneg _) e.wt_le).trans
    rw [Pi.sub_apply,Pi.sub_apply]
    apply (abs_sub _ _).trans
    unfold d
    linarith [part_lip k x y δ γ (e.p,e.a),part_lip k x y δ γ (e.p,e.b)]
  have h2 : |e.diff (part k x δ - part k y γ)| ≤ 2*c / radius k ^ 3 := by
    rw [Jump.diff_sub]
    apply (abs_sub _ _).trans
    apply (add_le_add (part_drop k x hd e ha) (part_drop k y hg e ha)).trans
    rw [← add_div,← mul_add]
  rw [← sq_abs,sq,he]
  refine (mul_le_mul h1 h2 (abs_nonneg _) (by unfold d; positivity)).trans ?_
  have h' := mul_le_mul_of_nonneg_left (rate_sq hd') hc
  unfold d
  field_simp
  linarith

lemma charge (k : ℕ) (x y : X) (hd : 0 ≤ δ) (hg : 0 ≤ γ)
    {S : Finset Jump} {M : ℕ} (hs : Good S) (hm : ∀ e ∈ S, e.p.m = M) :
    energy (part k x δ - part k y γ) S ≤ 192 * (rate (gap x y δ γ) / radius k)^2 := by
  have ht := telescope (capital x y M) (capital_anti _ _ _) hs hm (S.sup Jump.b)
    (fun e he => le_sup (f := Jump.b) he)
  have hu := ht.trans (by linarith [capital_nn x y M (S.sup Jump.b),capital_le x y M 0] :
    capital x y M 0 - capital x y M (S.sup Jump.b) ≤ 192)
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (sq_nonneg _))
  rw [sum_mul]
  apply sum_le_sum
  intro e he
  simpa only [hm e he] using sq_diff k x y hd hg e

lemma few_bands (x : X) (k : ℕ) (hd : 0 ≤ δ) :
    ∃ S : Finset ℕ, S.card ≤ 3 ∧ ∀ p : Site, p.1.m ∉ S → part k x δ p = 0 := by
  obtain ⟨S,hc,hs⟩ := few_windows x
  refine ⟨S.image (band k),card_image_le.trans hc,?_⟩
  intro p h
  by_contra hn
  obtain ⟨hu,hw⟩ := active_window hd hn
  exact h (mem_image.mpr ⟨_,hs _ hw,of_band hu⟩)

lemma part_energy (k : ℕ) (x y : X) (hd : 0 ≤ δ) (hg : 0 ≤ γ) :
    Bound (part k x δ - part k y γ) ((64 * (rate (gap x y δ γ) / radius k))^2) := by
  intro S hs
  obtain ⟨A,hA,hx⟩ := few_bands x k hd
  obtain ⟨B,hB,hy⟩ := few_bands y k hg
  let T := A ∪ B
  have hc : (T.card : ℝ) ≤ 6 := by
    exact_mod_cast (show T.card ≤ 6 from (card_union_le A B).trans (by omega))
  let V := S.filter fun e => e.p.m ∈ T
  have he : energy (part k x δ - part k y γ) S = energy (part k x δ - part k y γ) V := by
    apply energy_le_of_supported
    intro e _ hn
    have ha : e.p.m ∉ A := fun h => hn (mem_union_left _ h)
    have hb : e.p.m ∉ B := fun h => hn (mem_union_right _ h)
    simp only [Jump.diff,Pi.sub_apply,hx (e.p,e.b) ha,hx (e.p,e.a) ha,
      hy (e.p,e.b) hb,hy (e.p,e.a) hb,sub_self,mul_zero]
  rw [he]
  have hk : ∀ e ∈ V, e.p.m ∈ T := fun _ h => (mem_filter.mp h).2
  unfold energy
  rw [← sum_fiberwise_of_maps_to hk]
  apply (sum_le_card_nsmul _ _ (192 * (rate (gap x y δ γ) / radius k)^2) ?_).trans
  · rw [nsmul_eq_mul,mul_pow]
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
    nlinarith [sq_nonneg (rate (gap x y δ γ) / radius k)]
  · intro m _
    exact charge k x y hd hg
      (hs.mono ((filter_subset _ V).trans (filter_subset _ S)))
      (fun e he => (mem_filter.mp he).2)

end Bidual.Exact

