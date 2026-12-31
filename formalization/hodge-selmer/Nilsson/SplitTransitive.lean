module

public import Nilsson.SplitBasic

/-! Transitivity on isotropic vectors, then on their independent
orthogonal isotropic partners. -/

@[expose] public section
noncomputable section
namespace Nilsson.Split
open Module
open scoped Classical

variable {k : Type*} [Field k]

def Null (x : V k) := x ≠ 0 ∧ pair x x = 0

def Adjacent (x : V k) := pair e x = 0 ∧ pair x x = 0 ∧ ∀ t : k, x ≠ t • e

theorem self_iff (odd : (2 : k) ≠ 0) (x : V k) :
    pair x x = 0 ↔ x.1.1*x.2.1 + x.1.2*x.2.2 = 0 := by
  rw [show pair x x = 2*(x.1.1*x.2.1 + x.1.2*x.2.2) by unfold pair; ring,
    mul_eq_zero,or_iff_right odd]

theorem null_e : Null (e : V k) := by
  constructor
  · intro he
    exact one_ne_zero (show (1 : k) = 0 from congrArg (fun x : V k => x.1.1) he)
  simp [pair,e]

theorem adjacent_f : Adjacent (f : V k) := by
  refine ⟨by simp [pair,e,f],by simp [pair,f],fun t he => ?_⟩
  have hh := congrArg (fun x : V k => x.1.2) he
  simp [f,e] at hh

theorem adjacent_iff (odd : (2 : k) ≠ 0) (x : V k) :
    Adjacent x ↔ x.2.1 = 0 ∧ x.1.2*x.2.2 = 0 ∧ (x.1.2 ≠ 0 ∨ x.2.2 ≠ 0) := by
  have he : pair e x = x.2.1 := by simp [pair,e]
  rw [Adjacent,he,self_iff odd]
  constructor
  · rintro ⟨hc,hn,h⟩
    rw [hc,mul_zero,zero_add] at hn
    refine ⟨hc,hn,?_⟩
    by_contra! h0
    exact h x.1.1 (by ext <;> simp [e,hc,h0.1,h0.2])
  rintro ⟨hc,hn,h⟩
  refine ⟨hc,by rw [hc,mul_zero,zero_add,hn],fun t H => ?_⟩
  subst x
  simp [e] at h

theorem transitive (x : V k) (hx : Null x) : ∃ U : Iso k, U.val x = e := by
  by_cases hn : pair x e ≠ 0
  · obtain ⟨U,hu,_⟩ := exchange x e hx.2 null_e.2 hn
    exact ⟨U,hu⟩
  have hc : x.2.1 = 0 := by simpa [pair,e] using not_ne_iff.mp hn
  obtain ⟨y,hy,hxy,hey⟩ :
      ∃ y : V k, pair y y = 0 ∧ pair x y ≠ 0 ∧ pair y e ≠ 0 := by
    by_cases ha : x.1.1 ≠ 0
    · exact ⟨g,by simp [pair,g],by simpa [pair,g] using ha,by simp [pair,g,e]⟩
    replace ha := not_ne_iff.mp ha
    by_cases hb : x.1.2 ≠ 0
    · exact ⟨((0,0),(1,1)),by simp [pair],by simpa [pair,ha] using hb,by simp [pair,e]⟩
    replace hb := not_ne_iff.mp hb
    have hd : x.2.2 ≠ 0 := fun h => hx.1 (Prod.ext (Prod.ext ha hb) (Prod.ext hc h))
    exact ⟨((0,1),(1,0)),by simp [pair],by simpa [pair,ha] using hd,by simp [pair,e]⟩
  obtain ⟨U,hu,_⟩ := exchange x y hx.2 hy hxy
  obtain ⟨W,hw,_⟩ := exchange y e hy null_e.2 hey
  exact ⟨comp W U,by rw [comp_apply,hu,hw]⟩

theorem transitive_next (x : V k) (hx : Adjacent x) :
    ∃ U : Iso k, U.val e = e ∧ U.val x = f := by
  by_cases hn : pair x f ≠ 0
  · obtain ⟨U,hu,he⟩ := exchange x f hx.2.1 adjacent_f.2.1 hn
    exact ⟨U,he _ hx.1 adjacent_f.1,hu⟩
  have hd : x.2.2 = 0 := by simpa [pair,f] using not_ne_iff.mp hn
  have hc : x.2.1 = 0 := by simpa [pair,e] using hx.1
  have hb : x.1.2 ≠ 0 := fun h0 => hx.2.2 x.1.1 (by ext <;> simp [e,h0,hc,hd])
  have hh : pair (h : V k) h = 0 := by simp [pair,h]
  have heh : pair (e : V k) h = 0 := by simp [pair,e,h]
  obtain ⟨U,hu,he⟩ := exchange x h hx.2.1 hh (by simpa [pair,h] using hb)
  obtain ⟨W,hw,hwe⟩ := exchange h f hh adjacent_f.2.1 (by simp [pair,h,f])
  exact ⟨comp W U,by rw [comp_apply,he _ hx.1 heh,hwe _ heh adjacent_f.1],
    by rw [comp_apply,hu,hw]⟩

end Nilsson.Split
end
