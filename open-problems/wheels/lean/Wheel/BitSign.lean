import Wheel.Bits

namespace Wheel
noncomputable section

theorem sg_sub {a b : ℝ} {x y : Bit} (h : x≠y)
    (ha : a=0 ∨ sg a=x) (hb : b=0 ∨ sg b=y) (hn : a≠0 ∨ b≠0) :
    a-b≠0 ∧ sg (a-b)=x := by
  by_cases ea : a=0
  · have eb := hn.resolve_left (not_not.mpr ea)
    have h' := hb.resolve_left eb
    rw [ea, zero_sub, sg_neg eb, h']
    exact ⟨neg_ne_zero.mpr eb, (show ∀ x y : Bit, x≠y → y+1=x by decide +kernel) x y h⟩
  have h' := ha.resolve_left ea
  by_cases eb : b=0
  · rw [eb, sub_zero,h']
    exact ⟨ea,rfl⟩
  have h'' := hb.resolve_left eb
  subst x y
  rcases sg_sign h with ⟨ha',hb'⟩|⟨ha',hb'⟩
  · have hpos : 0 < a-b := by linarith
    refine ⟨hpos.ne',?_⟩
    rw [sg,sg,if_neg (not_lt.mpr hpos.le),if_neg (not_lt.mpr ha')]
  · have hneg : a-b < 0 := by linarith
    refine ⟨hneg.ne,?_⟩
    rw [sg,sg,if_pos hneg,if_pos ha']

theorem sg_mul' (a b : ℝ) : a*b = 0 ∨ sg (a*b)=sg a+sg b := by
  by_cases ha : a=0
  · left; simp [ha]
  by_cases hb : b=0
  · left; simp [hb]
  exact Or.inr (sg_mul ha hb)

/-- Conversion of a bracket identity to its parity consequence.
The order of two coordinates changes if and only if their two signs
have different flip bits.  In that case the determinant sign is forced. -/
theorem signed_minor {a b x y p h : ℝ}
    (hn : a*y≠0 ∨ x*b≠0) (he : p*h=a*y-x*b) :
    (sg a+sg x+(sg b+sg y))*(sg a+sg y) =
      (sg a+sg x+(sg b+sg y))*(sg p+sg h) := by
  by_cases h0 : sg a+sg y=sg x+sg b
  · have e : sg a+sg x+(sg b+sg y) = 0 := by
      rw [show sg a+sg x+(sg b+sg y)=(sg a+sg y)+(sg x+sg b) by ac_rfl,h0,bit_self]
    rw [e,zero_mul,zero_mul]
  obtain ⟨h₁,h₂⟩ := sg_sub h0 (sg_mul' a y) (sg_mul' x b) hn
  rw [← he] at h₁ h₂
  rw [sg_mul (left_ne_zero_of_mul h₁) (right_ne_zero_of_mul h₁)] at h₂
  rw [h₂]

theorem signed_expansion (p h₀ h₁ h₂ i j k : Bit) :
    (j+k)*(p+h₀)+(k+i)*(p+h₁)+(i+j)*(p+h₂) =
      i*(h₁+h₂)+j*(h₂+h₀)+k*(h₀+h₁) := by
  rw [show (j+k)*(p+h₀)+(k+i)*(p+h₁)+(i+j)*(p+h₂) =
    i*(h₁+h₂)+j*(h₂+h₀)+k*(h₀+h₁)+((i+j+k)+(i+j+k))*p by ring,
    bit_self,zero_mul,add_zero]

theorem crossing_parity {a b c x y z p h₀ h₁ h₂ : ℝ}
    (h₁' : b*z≠0 ∨ y*c≠0) (h₂' : c*x≠0 ∨ z*a≠0)
    (h₃' : a*y≠0 ∨ x*b≠0)
    (e₀ : p*h₀=b*z-y*c) (e₁ : p*h₁=c*x-z*a) (e₂ : p*h₂=a*y-x*b) :
    same3 (sg a) (sg b) (sg c) + same3 (sg x) (sg y) (sg z) =
    (sg a+sg x)*(sg h₁+sg h₂) + (sg b+sg y)*(sg h₂+sg h₀) +
    (sg c+sg z)*(sg h₀+sg h₁) := by
  rw [same3_diff, signed_minor h₁' e₀, signed_minor h₂' e₁, signed_minor h₃' e₂,
    signed_expansion]

end
end Wheel

