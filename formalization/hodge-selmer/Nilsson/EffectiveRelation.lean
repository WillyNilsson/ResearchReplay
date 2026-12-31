module

public import Nilsson.EffectivePatterns

/-!
# Unbounded discrepancy from a dependent list

Any nonempty relation suffices. Choosing one minus sign already
attains the maximum at the identity, so one does not need to pass
to a minimal relation or prescribe every even sign pattern.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Effective.Signs

open Finset
open scoped Classical

variable {I H : Type*} [AddGroup H] (S : Signs I H)

def flip (k i : I) : ℝ := if i = k then -1 else 1

def score (F : Finset I) (k : I) (g : H) := ∑ i ∈ F, flip k i * S.ε i g

theorem upper {F : Finset I} (h : S.Relation F) {k : I} (hk : k ∈ F) (g : H) :
    S.score F k g ≤ (F.card:ℝ) - 2 := by
  have he : ∏ i ∈ F, flip k i * S.ε i g = -1 := by
    rw [prod_mul_distrib,h,mul_one]
    simp [flip,hk]
  have hn : ∃ i ∈ F, flip k i * S.ε i g = -1 := by
    by_contra! hz
    have hu : ∏ i ∈ F, flip k i * S.ε i g = 1 := by
      apply prod_eq_one
      intro i hi
      have hh := hz i hi
      by_cases hj : i = k <;> rcases S.sign i g with hs|hs <;>
        rw [hs] at hh ⊢ <;> norm_num [flip,hj] at hh <;> norm_num [flip,hj]
    linarith
  obtain ⟨i,hi,hs⟩ := hn
  have hb : ∑ j ∈ F.erase i, flip k j * S.ε j g ≤ ∑ _j ∈ F.erase i, (1:ℝ) := by
    refine sum_le_sum (fun j _ => ?_)
    by_cases hj : j = k <;> rcases S.sign j g with e|e <;> rw [e] <;> norm_num [flip,hj]
  rw [sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem hi,
    Nat.cast_sub (card_pos.mpr ⟨i,hi⟩),Nat.cast_one] at hb
  rw [score, ← add_sum_erase _ _ hi,hs]
  linarith

theorem score_zero {F : Finset I} {k : I} (hk : k ∈ F) :
    S.score F k 0 = (F.card:ℝ) - 2 := by
  have he : ∑ j ∈ F.erase k, flip k j * S.ε j 0 = ∑ _j ∈ F.erase k, (1:ℝ) := by
    exact sum_congr rfl fun j hj => by simp [S.at_zero,flip,(mem_erase.mp hj).1]
  rw [score,← add_sum_erase _ _ hk,he,sum_const,nsmul_eq_mul,
    card_erase_of_mem hk,Nat.cast_sub (card_pos.mpr ⟨k,hk⟩),Nat.cast_one,
    S.at_zero,show flip k k = -1 by simp [flip]]
  ring

def weights (F : Finset I) (k : I) (m : ℕ) (i : I) : ℤ :=
  if i ∈ F then (if i = k then -(m:ℤ) else m) else 0

variable [Fintype I]

theorem cost_weight (F : Finset I) (k : I) (m : ℕ) :
    length (elliptic I) (weights F k m) = m * F.card := by
  have hm (i : I) : (weights F k m i).natAbs = if i ∈ F then m else 0 := by
    unfold weights
    split_ifs <;> simp
  rw [elliptic_length,mass]
  simp_rw [hm]
  rw [← sum_filter]
  simp [mul_comm]

theorem weight_score (F : Finset I) (k : I) (m : ℕ) (g : H) :
    S.exponentZ (weights F k m) g = m * S.score F k g := by
  have hw (i : I) : (weights F k m i : ℝ) = if i ∈ F then m * flip k i else 0 := by
    by_cases hi : i ∈ F <;> by_cases hj : i = k <;> simp [weights,flip,hi,hj]
  simp only [exponentZ,exponent,hw,ite_mul,zero_mul,← sum_filter,score,mul_sum,mul_assoc]
  simp

variable [Fintype H]

theorem relation {F : Finset I} (h : S.Relation F) {k : I} (hk : k ∈ F)
    (c : H) (hc : ∀ i, S.ε i c = -1) (m : ℕ) :
    S.level (fun i => (weights F k m i:ℝ)) = m * ((F.card:ℝ)-2) := by
  have he (g : H) : S.score F k (g+c) = - S.score F k g := by
    simp [score,S.add,hc,sum_neg_distrib]
  apply le_antisymm
  · obtain ⟨g,hg⟩ := S.attained (fun i => (weights F k m i:ℝ))
    rw [hg]
    change |S.exponentZ (weights F k m) g| ≤ _
    rw [S.weight_score,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have h' := S.upper h hk (g+c)
    rw [he] at h'
    exact abs_le.mpr ⟨by linarith,S.upper h hk g⟩
  have hh := S.weight_score F k m 0
  rw [S.score_zero hk] at hh
  rw [← hh]
  exact (le_abs_self _).trans (S.le_level _ 0)

/-- At weight w the Hodge inequality permits exactly m Lefschetz
factors, and the prescribed-generator inequality permits none. -/
theorem discrepancy (h : ¬ S.Independent) (c : H) (hc : ∀ i, S.ε i c = -1) (m : ℕ) :
    ∃ (v : I → ℤ) (w : ℕ), length (elliptic I) v = w ∧
      (∀ r : ℤ, S.level (fun i => (v i:ℝ)) + 2*r ≤ w ↔ r ≤ (m:ℤ)) ∧
      (∀ r : ℤ, (length (elliptic I) v:ℤ) + 2*r ≤ w ↔ r ≤ 0) := by
  unfold Independent at h
  push Not at h
  obtain ⟨F,hF,hn⟩ := h
  obtain ⟨k,hk⟩ := hn
  refine ⟨weights F k m,m * F.card,cost_weight _ _ _,?_,?_⟩
  · intro r
    rw [S.relation hF hk c hc,Nat.cast_mul]
    have he : (r:ℝ) ≤ m ↔ r ≤ (m:ℤ) := by exact_mod_cast Iff.rfl
    rw [← he]
    constructor <;> intro hh <;> linarith
  · intro r
    rw [cost_weight]
    omega

end Nilsson.Effective.Signs

#print axioms Nilsson.Effective.Signs.relation
#print axioms Nilsson.Effective.Signs.discrepancy
