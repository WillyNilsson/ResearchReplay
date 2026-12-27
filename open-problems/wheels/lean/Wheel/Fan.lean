import Wheel.Apart

/-!
Projective parity.  For a fixed auxiliary ray r, 'fan r a b c'
detects the triangle spanned projectively by r,a,b at c.  Moving from
c to d along an arc disjoint from [a,b] changes its value by the sum
of the two crossings of the other sides.  Formulas also cover the
case of a ray on the extension of a side.
-/

namespace Wheel
noncomputable section

def fan (r a b c : Pt) : Bit :=
  same3 (sg (det a b c)) (sg (det b r c)) (sg (det r a c))

def cut (r a c d : Pt) : Bit :=
  (sg (det r a c)+sg (det r a d)) * (sg (det c d r)+sg (det c d a))

variable {r a b c d : Pt}

theorem fan_flat (h : Apart a b c d)
    (hp : det r a b≠0) (h₁ : det b r c≠0) (h₂ : det r a c≠0)
    (hc : det a b c=0) : fan r a b c = 0 := by
  rw [fan, ← same3_rot]
  exact same3_neg _ _ _ (h.side_sign hp h₁ h₂ hc)

theorem fan_neg (h : Apart a b c c)
    (hp : det r a b≠0) (h₁ : det b r c≠0) (h₂ : det r a c≠0) :
    fan r a b (-c) = fan r a b c := by
  by_cases hc : det a b c=0
  · rw [fan_flat h hp h₁ h₂ hc, fan, ← same3_rot,det_neg₃ b r,det_neg₃ r a,
      sg_neg h₁,sg_neg h₂]
    exact same3_neg _ _ _ (fun he => (h.side_sign hp h₁ h₂ hc) (add_right_cancel he))
  · rw [fan,fan,det_neg₃,det_neg₃,det_neg₃,sg_neg hc,sg_neg h₁,sg_neg h₂,same3_inv]

theorem cut_neg (h : Apart a b c d)
    (hc : det r a c≠0) (hd : det r a d≠0) (hp : det c d r≠0) :
    cut r a c d + cut r (-a) c d = sg (det r a c)+sg (det r a d) := by
  rw [cut,cut,det_neg₂,det_neg₂,det_neg₃,sg_neg hc,sg_neg hd,
    show ∀ x y : Bit, x+1+(y+1)=x+y by decide +kernel]
  by_cases ha : det c d a=0
  · rw [h.no_plane hp ha,bit_self,zero_mul,zero_mul,add_zero]
  · rw [sg_neg ha,← mul_add,
      show ∀ x y : Bit, x+y+(x+(y+1))=1 by decide +kernel, mul_one]

theorem fan_change (h : Apart a b c d)
    (hp : det r a b≠0) (hq : det c d r≠0)
    (hc : det r a c≠0) (hd : det r a d≠0)
    (hc' : det b r c≠0) (hd' : det b r d≠0) :
    fan r a b c + fan r a b d = cut r a c d + cut r b c d := by
  have E₀ := plucker a b c d r
  have E₁ := plucker b r c d a
  have E₂ := plucker r a c d b
  rw [← det_cycle r a b] at E₁
  rw [det_cycle b r a] at E₂
  have ex (x : Pt) : det r b x = -det b r x := det_swap _ _ _
  by_cases h0 : det a b c=0 ∧ det a b d=0
  · have hm : Apart a b d c := h.swap.flip.swap
    rw [fan_flat h hp hc' hc h0.1,fan_flat hm hp hd' hd h0.2]
    have ha : det c d a=0 := by
      rw [h0.1,h0.2,mul_zero,mul_zero,sub_zero] at E₁
      exact (mul_eq_zero.mp E₁).resolve_left hp
    have hb : det c d b=0 := by
      rw [h0.1,h0.2,zero_mul,zero_mul,sub_zero] at E₂
      exact (mul_eq_zero.mp E₂).resolve_left hp
    rw [cut,cut,h.no_plane hq ha,h.flip.no_plane hq hb, bit_self,bit_self,bit_self,zero_mul,zero_mul,add_zero]
  have H₁ : det r a c*det a b d≠0 ∨ det r a d*det a b c≠0 := by
    by_cases h1 : det a b d=0
    · exact Or.inr (mul_ne_zero hd (fun h2 => h0 ⟨h2,h1⟩))
    · exact Or.inl (mul_ne_zero hc h1)
  have H₂ : det a b c*det b r d≠0 ∨ det a b d*det b r c≠0 := by
    by_cases h1 : det a b c=0
    · exact Or.inr (mul_ne_zero (fun h2 => h0 ⟨h1,h2⟩) hc')
    · exact Or.inl (mul_ne_zero h1 hd')
  rw [fan,fan,crossing_parity (Or.inl (mul_ne_zero hc' hd)) H₁ H₂ E₀ E₁ E₂,
    h.no_cross,zero_add,cut,cut,ex c,ex d,sg_neg hc',sg_neg hd',
    show ∀ x y : Bit, x+1+(y+1)=x+y by decide +kernel]
  ac_rfl

end
end Wheel

