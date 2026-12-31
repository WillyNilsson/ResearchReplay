module

public import Nilsson.SplitBinary
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Explicit block transformations splitting a diagonal quaternary form
of nonzero square determinant. -/

@[expose] public section
noncomputable section
namespace Nilsson.Split
open Module
open scoped Classical

variable {k : Type*} [Field k]

def weigh (a b : k) (x y : k × k) := a*x.1*y.1 + b*x.2*y.2

def spin (a b u v : k) : (k × k) →ₗ[k] (k × k) where
  toFun x := (u*x.1 - b*v*x.2, v*x.1 + a*u*x.2)
  map_add' x y := by apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring
  map_smul' t x := by
    apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply] <;> ring

theorem rotate (a b u v t : k) (h : a*u^2+b*v^2=t) (x y : k × k) :
    weigh a b (spin a b u v x) (spin a b u v y) = t * weigh 1 (a*b) x y := by
  simp only [weigh,spin,LinearMap.coe_mk,AddHom.coe_mk,← h]
  ring

def twist (s t r : k) : V k →ₗ[k] V k where
  toFun x := ((x.1.1 + s*x.2.1, x.1.2 + t*x.2.2),
    (x.1.1 - s*x.2.1, r*(x.1.2 - t*x.2.2)))
  map_add' x y := by
    apply Prod.ext <;> apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring
  map_smul' c x := by
    apply Prod.ext <;> apply Prod.ext <;>
      simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply] <;> ring

theorem twist_pair (odd : (2 : k) ≠ 0) (m n r : k) (hm : m ≠ 0) (hr : n*r^2=m) (x y : V k) :
    let U := twist (2 : k)⁻¹ (2*m)⁻¹ r
    weigh 1 m (U x).1 (U y).1 - weigh 1 n (U x).2 (U y).2 = pair x y := by
  dsimp only [twist,LinearMap.coe_mk,AddHom.coe_mk,weigh,pair]
  rw [show ∀ x y, n * (r*x) * (r*y) = m*x*y from fun x y => by rw [← hr]; ring]
  field_simp
  ring

def diagonalPair (a b c d : k) (x y : V k) := weigh a b x.1 y.1 + weigh c d x.2 y.2

theorem rotated [Finite k] (odd : (2 : k) ≠ 0) (a b c d : k)
    (nz : a*b*(c*d) ≠ 0) (h : IsSquare (a*b*(c*d))) :
    ∃ U : V k ≃ₗ[k] V k, ∀ x y, diagonalPair a b c d (U x) (U y) = pair x y := by
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp nz
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hl
  obtain ⟨hc,hd⟩ := mul_ne_zero_iff.mp hr
  obtain ⟨u,v,hu⟩ := binary a b 1 ha hb
  obtain ⟨u',v',hu'⟩ := binary c d (-1) hc hd
  obtain ⟨w,hw⟩ := h
  have he : c*d*(w/(c*d))^2 = a*b := by
    field_simp
    rw [pow_two,← hw]
    ring
  let T := twist (2 : k)⁻¹ (2*(a*b))⁻¹ (w/(c*d))
  let U := (LinearMap.prodMap (spin a b u v) (spin c d u' v')).comp T
  have hp (x y : V k) : diagonalPair a b c d (U x) (U y) = pair x y := by
    simp only [diagonalPair,U,LinearMap.comp_apply,LinearMap.prodMap_apply,
      rotate _ _ _ _ _ hu,rotate _ _ _ _ _ hu',one_mul,neg_mul,← sub_eq_add_neg]
    exact twist_pair odd _ _ _ hl he x y
  have hi : Function.Injective U := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro x hx
    apply (Submodule.mem_bot k).mpr
    apply perfect
    intro y
    rw [← hp,LinearMap.mem_ker.mp hx]
    simp [diagonalPair,weigh]
  have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi
  exact ⟨LinearEquiv.ofBijective U ⟨hi,hsur⟩,hp⟩

end Nilsson.Split
end
