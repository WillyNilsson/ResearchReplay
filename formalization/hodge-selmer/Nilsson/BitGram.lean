module

public import Nilsson.BitCubic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.Ring

/-! Compare two split pairings differing by multiplication in
the two-factor algebra. The determinant detects the second squareclass
once the first one has been fixed. -/

@[expose] public section
noncomputable section
namespace Nilsson.Bit
open Module LinearMap
open scoped Classical

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

def pulled (P : (k × E) ≃ₗ[k] Split.V k) : LinearMap.BilinForm k (k × E) :=
  (Split.form k).comp P.toLinearMap P.toLinearMap

theorem pulled_left (P : (k × E) ≃ₗ[k] Split.V k) (x : k × E)
    (h : ∀ y, pulled P x y = 0) : x = 0 := by
  apply P.injective
  rw [map_zero]
  apply Split.perfect
  intro z
  obtain ⟨y,rfl⟩ := P.surjective z
  exact h y

theorem represent (P : (k × E) ≃ₗ[k] Split.V k) (φ : k × E →ₗ[k] k) :
    ∃ a : k × E, ∀ x, pulled P a x = φ x := by
  let ψ := φ.comp P.symm.toLinearMap
  let a : Split.V k := ((ψ Split.g,ψ Split.h),(ψ Split.e,ψ Split.f))
  refine ⟨P.symm a,fun x => ?_⟩
  change Split.pair (P (P.symm a)) (P x) = _
  rw [P.apply_symm_apply]
  have hh (v : Split.V k) : Split.pair a v = ψ v := by
    conv_rhs => rw [Split.expand v]
    simp only [map_add,map_smul,smul_eq_mul,Split.pair,a]
    ring
  rw [hh]
  exact congrArg φ (P.symm_apply_apply x)

variable [Finite E]

theorem gram_det (P Q : (k × E) ≃ₗ[k] Split.V k) (a : k × E)
    (hm : ∀ x y, pulled P x y = pulled Q (a*x) y) :
    IsSquare (a.1 * Algebra.norm k a.2) := by
  let B := pulled Q
  let U := (P.trans Q.symm).toLinearMap
  let D := LinearMap.prodMap (Algebra.lmul k k a.1) (Algebra.lmul k E a.2)
  have he : B.compLeft D = B.comp U U := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change pulled Q (a*x) y = Split.pair (Q (Q.symm (P x))) (Q (Q.symm (P y)))
    rw [← hm,Q.apply_symm_apply,Q.apply_symm_apply]
    rfl
  let b := Module.finBasis k (k × E)
  have hn : B.Nondegenerate := by
    refine ⟨pulled_left Q,fun x h => pulled_left Q x (fun y => ?_)⟩
    exact (Split.swap (Q x) (Q y)).trans (h y)
  have hd := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hn
  have hh := congrArg (fun M => (LinearMap.BilinForm.toMatrix b M).det) he
  change (LinearMap.BilinForm.toMatrix b (B.compLeft D)).det = (LinearMap.BilinForm.toMatrix b (B.comp U U)).det at hh
  rw [LinearMap.BilinForm.toMatrix_compLeft,LinearMap.BilinForm.toMatrix_comp b b,
    Matrix.det_mul,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_transpose,
    LinearMap.det_toMatrix,LinearMap.det_toMatrix,mul_right_comm _ (LinearMap.BilinForm.toMatrix b B).det] at hh
  have hD : LinearMap.det D = a.1 * Algebra.norm k a.2 := by
    unfold D
    rw [LinearMap.det_prodMap,LinearMap.det_ring,Algebra.norm_apply]
    exact congrArg (· * _) (mul_one a.1)
  exact ⟨LinearMap.det U,hD.symm.trans (mul_right_cancel₀ hd hh)⟩

theorem normalized_squares (d : finrank k E = 3)
    (P Q : (k × E) ≃ₗ[k] Split.V k) (a : k × E)
    (hm : ∀ x y, pulled P x y = pulled Q (a*x) y) (hs : IsSquare a.1) :
    ∃ u : k × E, u*u = a := by
  have ha (x : k × E) (h : a*x = 0) : x = 0 := by
    apply pulled_left P
    intro y
    rw [hm,h,map_zero,LinearMap.zero_apply]
  have h₁ : a.1 ≠ 0 := by
    intro h
    have hh := ha (1,0) (by ext <;> simp [h])
    exact one_ne_zero (show (1 : k) = 0 from congrArg Prod.fst hh)
  have h₂ : a.2 ≠ 0 := by
    intro h
    have hh := ha (0,1) (by ext <;> simp [h])
    exact one_ne_zero (show (1 : E) = 0 from congrArg Prod.snd hh)
  obtain ⟨x,hx⟩ := hs
  obtain ⟨b,hb⟩ := gram_det P Q a hm
  have hn : IsSquare (Algebra.norm k a.2) := by
    refine ⟨b/x,?_⟩
    rw [← pow_two,div_pow,pow_two,pow_two,← hb,← hx,
      mul_div_cancel_left₀ _ h₁]
  obtain ⟨y,hy⟩ := norm_square d a.2 h₂ hn
  exact ⟨(x,y),Prod.ext hx.symm hy.symm⟩

end Nilsson.Bit
end
