import Skew.Moments

/-! Walsh rows used for repeated block sizes. -/

namespace Canopy
noncomputable section
open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

private def entry (a z : Bool) : ℝ := if a && z then -1 else 1

def walsh (a z : I → Bool) : ℝ := ∏ k, entry (a k) (z k)

omit [Fintype I] in
private def toggle (i : I) (z : I → Bool) := Function.update z i (!(z i))

omit [Fintype I] in
private lemma toggle_twice (i : I) (z : I → Bool) : toggle i (toggle i z) = z := by
  funext k
  by_cases h : k = i
  · subst k
    simp [toggle]
  · simp [toggle,h]

private def switchBit (i : I) : Equiv.Perm (I → Bool) :=
  ⟨toggle i,toggle i,toggle_twice i,toggle_twice i⟩

private lemma switched (a z : I → Bool) (i : I) :
    walsh a (switchBit i z) = (if a i then -1 else 1) * walsh a z := by
  change walsh a (toggle i z) = _
  unfold walsh
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun k => entry (a k) (z k))
    (mem_univ i)]
  have he : (∏ k ∈ univ.erase i, entry (a k) (toggle i z k)) =
      ∏ k ∈ univ.erase i, entry (a k) (z k) := by
    refine prod_congr rfl fun k hk => ?_
    have h := (mem_erase.mp hk).1
    simp [toggle,h]
  rw [he, ← mul_assoc]
  congr 1
  unfold toggle
  rw [Function.update_self]
  cases a i <;> cases z i <;> norm_num [entry]

theorem walsh_balanced (a : I → Bool) (i : I) (ha : a i = true) :
    (∑ z, walsh a z) = 0 := by
  have h := Equiv.sum_comp (switchBit i) (walsh a)
  simp only [switched,ha,if_true,neg_one_mul,sum_neg_distrib] at h
  linarith

theorem walsh_orthogonal (a b : I → Bool) (hab : a ≠ b) : dot (walsh a) (walsh b) = 0 := by
  have hex : ∃ i, a i ≠ b i := by
    by_contra! h
    exact hab (funext h)
  obtain ⟨i,hi⟩ := hex
  have flip (z : I → Bool) :
      walsh a (switchBit i z) * walsh b (switchBit i z) = -(walsh a z * walsh b z) := by
    rw [switched,switched]
    cases ha : a i <;> cases hb : b i <;> simp_all
  have h := Equiv.sum_comp (switchBit i) (fun z => walsh a z * walsh b z)
  simp only [flip,sum_neg_distrib] at h
  unfold dot
  linarith

end
end Canopy
