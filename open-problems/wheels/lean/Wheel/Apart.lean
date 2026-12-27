import Wheel.Det
import Wheel.BitSign

namespace Wheel
noncomputable section

/-- Two coefficients of one sign, with at least one nonzero entry. -/
def Together (s t : ℝ) : Prop :=
  (0≤s ∧ 0≤t ∧ 0<s+t) ∨ (s≤0 ∧ t≤0 ∧ s+t<0)

theorem Together.diag {s : ℝ} (h : s≠0) : Together s 0 := by
  rcases h.lt_or_gt with h|h
  · right; exact ⟨h.le, le_rfl, by simpa⟩
  · left; exact ⟨h.le, le_rfl, by simpa⟩

theorem Together.sign {s t : ℝ} (h : sg s≠sg t) : Together (-t) s := by
  rcases sg_sign h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · left; exact ⟨by linarith,h₁,by linarith⟩
  · right; exact ⟨by linarith,h₁.le,by linarith⟩

theorem Together.equal {s t : ℝ} (hs : s≠0) (_ht : t≠0) (h : sg s=sg t) :
    Together s t := by
  rw [sg,sg] at h
  split_ifs at h with h₁ h₂ h₂
  · right; exact ⟨h₁.le,h₂.le,by linarith⟩
  · exact (one_ne_zero h).elim
  · exact (zero_ne_one h).elim
  · have hs' : 0 < s := lt_of_le_of_ne (not_lt.mp h₁) hs.symm
    left; exact ⟨hs'.le, not_lt.mp h₂, by linarith⟩

variable {a b c d r : Pt}

theorem Apart.no_join (h : Apart a b c d) {s t u v : ℝ}
    (hs : Together s t) (hu : Together u v) :
    s • a + t • b + (u • c + v • d) ≠ 0 := by
  intro eq
  rcases hs with ⟨ha,hb,hst⟩|⟨ha,hb,hst⟩ <;>
    rcases hu with ⟨hc,hd,huv⟩|⟨hc,hd,huv⟩
  · exact (h s t u v ha hb hc hd hst huv).2 (eq_neg_of_add_eq_zero_left eq)
  · apply (h s t (-u) (-v) ha hb (by linarith) (by linarith) hst (by linarith)).1
    rw [neg_smul,neg_smul,← neg_add]
    exact eq_neg_of_add_eq_zero_left eq
  · apply (h (-s) (-t) u v (by linarith) (by linarith) hc hd (by linarith) huv).1
    rw [neg_smul,neg_smul,← neg_add,eq_neg_of_add_eq_zero_left eq,neg_neg]
  · apply (h (-s) (-t) (-u) (-v) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith)).2
    rw [neg_smul,neg_smul,neg_smul,neg_smul,← neg_add,← neg_add,
        eq_neg_of_add_eq_zero_left eq,neg_neg]

theorem Apart.no_cross (h : Apart a b c d) :
    (sg (det a b c)+sg (det a b d)) * (sg (det c d a)+sg (det c d b)) = 0 := by
  by_cases h₁ : sg (det a b c)=sg (det a b d)
  · rw [h₁,bit_self,zero_mul]
  by_cases h₂ : sg (det c d a)=sg (det c d b)
  · rw [h₂,bit_self,mul_zero]
  apply False.elim
  apply h.no_join (Together.sign h₂) (Together.sign h₁)
  rw [neg_smul,neg_smul,← show det a b c • d - det a b d • c +
    det c d a • b - det c d b • a = 0 from four a b c d]
  abel

theorem Apart.no_plane {r : Pt} (h : Apart a b c d)
    (h₁ : det c d r≠0) (h₂ : det c d a=0) :
    sg (det r a c) = sg (det r a d) := by
  by_contra h₃
  apply h.no_join (Together.diag h₁) (Together.sign h₃)
  have he := four r a c d
  rw [h₂,zero_smul,sub_zero] at he
  rw [zero_smul,add_zero,neg_smul,← he]
  abel

theorem Apart.side_sign (h : Apart a b c d)
    (hp : det r a b≠0) (h₁ : det b r c≠0) (h₂ : det r a c≠0)
    (hc : det a b c=0) : sg (det b r c) ≠ sg (det r a c) := by
  intro eq
  apply h.no_join (Together.equal h₁ h₂ eq) (Together.diag (neg_ne_zero.mpr hp))
  have he := four r a b c
  rw [show det b c a = 0 from (det_cycle a b c).symm.trans hc,
      show det b c r = -det b r c by rw [det_cycle b c r, det_swap r c b, ←det_cycle b r c],
      neg_smul,zero_smul,sub_zero] at he
  have he' := congrArg Neg.neg he
  rw [neg_zero] at he'
  rw [neg_smul,zero_smul,add_zero,←he']
  abel

end
end Wheel

