import Bidual.Frame

/-!
# A uniform bound on the variation of all measurements

Each weighted increment, except a first one, is paid for by a drop of two
consecutive tail radii. Its cost is independent of the chosen coordinate.
A first increment can be charged directly to the distance.
-/
noncomputable section
open Finset
namespace Bidual

variable {x y : X} {δ γ : ℝ} {S : Finset Jump} {m : ℕ}

lemma telescope (f : ℕ → ℝ) (hf : Antitone f) (hs : Good S)
    (hm : ∀ e ∈ S, e.p.m = m) (t : ℕ) (ht : ∀ e ∈ S, e.b ≤ t) :
    ∑ e ∈ S, (f e.a - f e.b) ≤ f 0 - f t := by
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨e,he,hmax⟩ := S.exists_max_image Jump.b hn
      have hh := ih (S.erase e) (erase_ssubset he) (hs.mono (erase_subset _ _))
        (fun i hi => hm i (mem_of_mem_erase hi)) e.a (by
          intro i hi
          obtain ⟨hne,hi⟩ := mem_erase.mp hi
          rcases hs hi he hne with h|h|h
          · exact (h ((hm _ hi).trans (hm _ he).symm)).elim
          · exact h
          · exact (not_le.mpr i.ab ((hmax _ hi).trans h)).elim)
      rw [← sum_erase_add _ _ he]
      linarith [hf (ht _ he)]
    · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
      exact sub_nonneg.mpr (hf (Nat.zero_le _))

def reserve (x : X) (m t : ℕ) :=
  if 0 < window x m then
    (tau x (time m t - 1) + tau x (time m t)) / radius m
  else 0

lemma reserve_nonneg (x : X) (m t : ℕ) : 0 ≤ reserve x m t := by
  unfold reserve
  split
  · exact div_nonneg (add_nonneg (tau_nonneg _ _) (tau_nonneg _ _)) (radius_pos _).le
  · exact le_rfl

lemma reserve_le (x : X) (m t : ℕ) : reserve x m t ≤ 8 := by
  unfold reserve
  split
  · next h =>
      apply (div_le_iff₀ (radius_pos m)).mpr
      linarith [(window_support h).2,size_norm x,tau_norm x (time m t - 1),tau_norm x (time m t)]
  · norm_num

lemma reserve_anti (x : X) (m : ℕ) : Antitone (reserve x m) := by
  intro a b h
  unfold reserve
  split
  · exact div_le_div_of_nonneg_right
      (add_le_add (tau_antitone _ (Nat.sub_le_sub_right (time_mono _ h) _))
        (tau_antitone _ (time_mono _ h))) (radius_pos _).le
  · exact le_rfl

lemma no_window (hd : 0 ≤ δ) {p : Label} (hw : ¬ 0 < window x p.m) (t : ℕ) :
    frame x δ (p,t) = 0 :=
  le_antisymm (not_lt.mp fun h => hw (frame_window hd h)) (frame_nonneg _ _ _)

lemma variation (x : X) (hd : 0 ≤ δ) (e : Jump) (ha : e.a ≠ 0) :
    |e.diff (frame x δ)| ≤ reserve x e.p.m e.a - reserve x e.p.m e.b := by
  by_cases hw : 0 < window x e.p.m
  · simp only [reserve, if_pos hw, Jump.diff,Jump.wt,if_neg ha,abs_div,
      abs_of_pos (radius_pos _),inv_mul_eq_div,← sub_div]
    apply div_le_div_of_nonneg_right _ (radius_pos _).le
    have hu := time_mono e.p.m e.ab.le
    have h1 := tau_antitone x hu
    have h2 := tau_antitone x (Nat.sub_le_sub_right hu 1)
    have h3 := add_le_add h2 h1
    apply abs_max_le (by rw [sub_self,abs_zero]; exact sub_nonneg.mpr h3)
    rw [sub_sub_sub_cancel_right]
    apply abs_min_le (by rw [sub_self,abs_zero]; exact sub_nonneg.mpr h3)
    apply abs_min_le
    · exact abs_le.mpr ⟨by linarith,by linarith⟩
    · exact abs_le.mpr ⟨by linarith,by linarith⟩
  · simp [reserve,hw,Jump.diff,no_window hd hw]

def budget (x y : X) (d : ℝ) (m t : ℕ) :=
  reserve x m t + reserve y m t + (if t = 0 then d else 0)

lemma budget_anti (x y : X) {d : ℝ} (hd : 0 ≤ d) (m : ℕ) : Antitone (budget x y d m) := by
  intro a b h
  apply add_le_add (add_le_add (reserve_anti _ _ h) (reserve_anti _ _ h))
  split_ifs <;> first | exact le_rfl | exact hd | omega

def gap (x y : X) (δ γ : ℝ) := dist x y + |δ-γ|

lemma gap_nonneg (x y : X) (δ γ : ℝ) : 0 ≤ gap x y δ γ := by unfold gap; positivity

lemma by_gap (x y : X) (δ γ : ℝ) (e : Jump) :
    |e.diff (frame x δ - frame y γ)| ≤ 2 * gap x y δ γ := by
  rw [Jump.diff,abs_mul,abs_of_pos e.wt_pos]
  apply (mul_le_of_le_one_left (abs_nonneg _) e.wt_le).trans
  rw [Pi.sub_apply,Pi.sub_apply,two_mul]
  exact (abs_sub _ _).trans (add_le_add (frame_lip _ _ _ _ _) (frame_lip _ _ _ _ _))

lemma by_budget (x y : X) (hd : 0 ≤ δ) (hg : 0 ≤ γ) (e : Jump) :
    |e.diff (frame x δ - frame y γ)| ≤
        budget x y (gap x y δ γ) e.p.m e.a - budget x y (gap x y δ γ) e.p.m e.b := by
  have hb : e.b ≠ 0 := (lt_of_le_of_lt (Nat.zero_le _) e.ab).ne'
  by_cases ha : e.a = 0
  · rw [Jump.diff, Jump.wt,if_pos ha,one_mul,ha,
      ((frame_valid x hd).sub (frame_valid y hg)).zero,sub_zero,Pi.sub_apply]
    apply (frame_lip _ _ _ _ _).trans
    simp only [budget,if_neg hb,if_true,gap]
    linarith [reserve_anti x e.p.m (Nat.zero_le e.b),reserve_anti y e.p.m (Nat.zero_le e.b)]
  · rw [Jump.diff_sub]
    apply (abs_sub _ _).trans
    simp only [budget,if_neg ha,if_neg hb]
    linarith [variation x hd e ha,variation y hg e ha]

lemma one_scale (x y : X) (hd : 0 ≤ δ) (hg : 0 ≤ γ)
    (hs : Good S) (hm : ∀ e ∈ S, e.p.m = m) :
    energy (frame x δ - frame y γ) S ≤ 2 * gap x y δ γ * (16 + gap x y δ γ) := by
  let d := gap x y δ γ
  have hp := gap_nonneg x y δ γ
  have hu := telescope (budget x y d m) (budget_anti _ _ hp _) hs hm (S.sup Jump.b)
    (fun e he => le_sup (f := Jump.b) he)
  have he (t : ℕ) : 0 ≤ budget x y d m t := by
    apply add_nonneg (add_nonneg (reserve_nonneg _ _ _) (reserve_nonneg _ _ _))
    split <;> [exact hp;exact le_rfl]
  have hi : budget x y d m 0 ≤ 16 + d := by
    simp only [budget,if_true]
    linarith [reserve_le x m 0, reserve_le y m 0]
  have hsum : ∑ e ∈ S, |e.diff (frame x δ - frame y γ)| ≤ 16 + d := by
    refine le_trans ?_ (hu.trans (by linarith [he (S.sup Jump.b)]))
    apply sum_le_sum
    intro e hh
    have hq := by_budget x y hd hg e
    simpa only [hm e hh] using hq
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * gap x y δ γ))
  rw [mul_sum]
  apply sum_le_sum
  intro e _
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (by_gap _ _ _ _ _) (abs_nonneg _)

end Bidual

