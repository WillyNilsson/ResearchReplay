module

public import Nilsson.BitLabels
public import Nilsson.BitOrbit
import Mathlib.Tactic.Ring

/-! Exact count of split self-adjoint operators of module type (1,3)
whose derivative-weighted test is a square. -/

@[expose] public section
noncomputable section
namespace Nilsson.Bit
open Module
open scoped Classical

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

def Accepted (E : Type*) [Field E] [Algebra k E] (T : Operator k) :=
  ∃ s : Labels k E, accepts s T

theorem shift_accepts (s : Labels k E) (σ : Gal(E/k)) (T : Operator k) (h : accepts s T) :
    accepts (shift s σ) T := by
  obtain ⟨sym,P,hp,hs⟩ := h
  let U := (LinearEquiv.refl k k).prodCongr σ.symm.toLinearEquiv
  refine ⟨sym,U.trans P,fun x => ?_,?_⟩
  · change T (P (U x)) = P (U (theta (shift s σ)*x))
    rw [hp]
    apply congrArg P
    exact Prod.ext rfl (show s.2.val * σ.symm x.2 = σ.symm (σ s.2.val * x.2) by
      rw [map_mul,σ.symm_apply_apply])
  rw [shift_delta]
  have hu : U (1,0) = (1,0) := Prod.ext rfl (map_zero σ.symm)
  change IsSquare (delta s * Split.pair (P (U (1,0))) (P (U (1,0))))
  rw [hu]
  exact hs

variable [Finite E] (d : finrank k E = 3)
include d

theorem operator_charpoly (s : Labels k E) (P : Chart k E)
    (T : Operator k) (ht : realizes s P T) : T.charpoly = poly s := by
  let D := LinearMap.prodMap (Algebra.lmul k k s.1) (Algebra.lmul k E s.2.val)
  have he : T = P.conj D := by
    rw [← act_eq _ _ _ ht]
    rfl
  rw [he,LinearEquiv.charpoly_conj]
  unfold D
  rw [LinearMap.charpoly_prodMap,scalar_charpoly,cubic_charpoly d]
  rfl

theorem multiplicity (T : Operator k) (ht : Accepted E T) :
    Nat.card {s : Labels k E // accepts s T} = 3 := by
  obtain ⟨s,hs⟩ := ht
  let f : Gal(E/k) → {s : Labels k E // accepts s T} :=
    fun σ => ⟨shift s σ,shift_accepts s σ T hs⟩
  have hi : Function.Injective f :=
    fun _ _ h => shift_injective d s (congrArg Subtype.val h)
  have sur : Function.Surjective f := by
    rintro ⟨r,hr⟩
    obtain ⟨P,hp,_⟩ := hs.2
    obtain ⟨Q,hq,_⟩ := hr.2
    obtain ⟨σ,hσ⟩ := shift_exhaust d s r
      ((operator_charpoly d s P T hp).symm.trans (operator_charpoly d r Q T hq))
    exact ⟨σ,Subtype.ext hσ⟩
  have := Finite.of_injective _ (algebraMap k E).injective
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi,sur⟩),IsGalois.card_aut_eq_finrank,d]

theorem per_label (odd : (2 : k) ≠ 0) (s : Labels k E) :
    Nat.card {T // accepts s T} * 4 = 2 * Nat.card k ^ 2 * (Nat.card k ^ 2 - 1)^2 := by
  obtain ⟨Q,hq⟩ := normal_exists d s odd
  have := Finite.of_injective _ (algebraMap k E).injective
  rw [← orbit_count s Q hq d odd,← Nat.card_congr (isometry Q),Split.orthogonal_card odd]

def interchange (k E : Type*) [Field k] [Field E] [Algebra k E] :
    (Σ s : Labels k E, {T // accepts s T}) ≃
      (Σ T : {T : Operator k // Accepted E T}, {s : Labels k E // accepts s T.val}) where
  toFun x := ⟨⟨x.2.val,x.1,x.2.property⟩,x.1,x.2.property⟩
  invFun x := ⟨x.2.val,x.1.val,x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem count (odd : (2 : k) ≠ 0) :
    6 * Nat.card {T : Operator k // Accepted E T} =
      Nat.card k ^ 4 * (Nat.card k ^ 2 - 1)^3 := by
  have := Finite.of_injective _ (algebraMap k E).injective
  let := Fintype.ofFinite (Labels k E)
  have : Finite (Operator k) :=
    Finite.of_injective (fun T : Operator k => (T : Split.V k → Split.V k)) DFunLike.coe_injective
  let := Fintype.ofFinite {T : Operator k // Accepted E T}
  have hh := congrArg (· * 4) (Nat.card_congr (interchange k E)).symm
  rw [Nat.card_sigma,Nat.card_sigma] at hh
  have hm (T : {T : Operator k // Accepted E T}) := multiplicity d T.val T.property
  simp_rw [hm] at hh
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,
    Finset.sum_mul] at hh
  simp_rw [per_label d odd] at hh
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,← Nat.card_eq_fintype_card,labels_count d] at hh
  rw [show Nat.card k ^ 3 - Nat.card k = Nat.card k * (Nat.card k^2 - 1) by
    rw [Nat.mul_sub,mul_one,pow_succ' (Nat.card k) 2]] at hh
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
  convert hh using 1 <;> ring

end Nilsson.Bit
end
