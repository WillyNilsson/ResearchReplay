module

public import Nilsson.SplitTransitive
import Mathlib.Tactic.Ring

/-! The stabilizer of an ordered maximal isotropic frame consists
of the alternating shears, with one parameter. -/

@[expose] public section
noncomputable section
namespace Nilsson.Split
open Module
open scoped Classical

variable {k : Type*} [Field k]

abbrev First (k : Type*) [Field k] := {U : Iso k // U.val e = e}
abbrev Both (k : Type*) [Field k] := {U : First k // U.val.val f = f}

def shear (t : k) : V k →ₗ[k] V k where
  toFun x := ((x.1.1 - t*x.2.2,x.1.2 + t*x.2.1),x.2)
  map_add' x y := by ext <;> simp <;> ring
  map_smul' c x := by ext <;> simp <;> ring

def shearFrame (t : k) : Both k := by
  have he (x y : V k) : pair (shear t x) (shear t y) = pair x y := by
    change pair ((x.1.1 - t*x.2.2,x.1.2 + t*x.2.1),x.2)
      ((y.1.1 - t*y.2.2,y.1.2 + t*y.2.1),y.2) = _
    unfold pair
    ring
  refine ⟨⟨make _ he,?_⟩,?_⟩
  · change shear t e = e
    ext <;> simp [shear,e]
  change shear t f = f
  ext <;> simp [shear,f]

theorem fixed_tail (u : Both k) (v : V k) : (u.val.val.val v).2 = v.2 := by
  have he := u.val.val.property e v
  have hf := u.val.val.property f v
  rw [u.val.property] at he
  rw [u.property] at hf
  exact Prod.ext (by simpa [e,pair] using he) (by simpa [f,pair] using hf)

theorem stabilizer (odd : (2 : k) ≠ 0) : Function.Bijective (shearFrame (k := k)) := by
  constructor
  · intro s t hst
    have hh := congrArg (fun u : Both k => (u.val.val.val g).1.2) hst
    change (g : V k).1.2 + s * (g : V k).2.1 = (g : V k).1.2 + t * (g : V k).2.1 at hh
    simpa [g] using hh
  intro u
  let U := u.val.val.val
  let t := (U g).1.2
  have hg : (U g).2 = (1,0) := fixed_tail u g
  have hh : (U h).2 = (0,1) := fixed_tail u h
  have ha : (U g).1.1 = 0 := by
    have he := (self_iff odd (U g)).mp
      ((u.val.val.property g g).trans (by simp [g,pair]))
    simpa only [hg,mul_one,mul_zero,add_zero] using he
  have hb : (U h).1.2 = 0 := by
    have he := (self_iff odd (U h)).mp
      ((u.val.val.property h h).trans (by simp [h,pair]))
    simpa only [hh,mul_one,mul_zero,zero_add] using he
  have hc : (U h).1.1 = -t := by
    have he : pair (U h) (U g) = 0 := (u.val.val.property h g).trans (by simp [g,h,pair])
    apply eq_neg_of_add_eq_zero_left
    simpa only [t,pair,hh,hg,mul_one,one_mul,mul_zero,zero_mul,add_zero] using he
  have he : shear t e = U e := (shearFrame t).val.property.trans u.val.property.symm
  have hf : shear t f = U f := (shearFrame t).property.trans u.property.symm
  have h₁ : shear t g = U g := by
    refine Prod.ext (Prod.ext ?_ ?_) hg.symm
    · rw [ha]
      simp [shear,g]
    change (g : V k).1.2 + t * (g : V k).2.1 = t
    simp [g]
  have h₂ : shear t h = U h := by
    refine Prod.ext (Prod.ext ?_ ?_) hh.symm
    · rw [hc]
      simp [shear,h]
    rw [hb]
    simp [shear,h]
  refine ⟨t,Subtype.ext (Subtype.ext (Subtype.ext (LinearEquiv.ext fun v => ?_)))⟩
  change shear t v = U v
  rw [expand v]
  simp only [map_add,map_smul,he,hf,h₁,h₂]

theorem both_count (odd : (2 : k) ≠ 0) : Nat.card (Both k) = Nat.card k :=
  Nat.card_congr (Equiv.ofBijective shearFrame (stabilizer odd)).symm

end Nilsson.Split
end
