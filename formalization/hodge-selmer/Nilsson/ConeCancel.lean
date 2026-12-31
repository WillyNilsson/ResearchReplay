module

public import Nilsson.ConeEstimate
public import Nilsson.ConeLine
import Mathlib.Algebra.GroupWithZero.Units.Equiv
import Mathlib.Tactic.Ring

/-! The rank-one polar case cancels exactly after averaging in t. -/

@[expose] public section
noncomputable section
namespace Nilsson.Cone
open Matrix Module Finset
open scoped Classical

variable {k ι : Type*} [Field k] [Fintype k] (χ : AddChar (Matrix ι ι k) ℂ)

theorem scalar_sum (A : Matrix ι ι k) (h : ∃ t : k, χ (t • A) ≠ 1) (a : k) :
    ∑ t : k, χ ((t*a^2) • A) = if a = 0 then (Fintype.card k : ℂ) else 0 := by
  split
  next ha => simp [ha]
  next ha =>
    obtain ⟨z,hz⟩ := h
    have hh := Equiv.sum_comp (Equiv.addRight (z/a^2)) (fun t => χ ((t*a^2) • A))
    simp only [Equiv.coe_addRight,add_mul,div_mul_cancel₀ _ (pow_ne_zero _ ha),
      add_smul,χ.map_add_eq_mul,← sum_mul] at hh
    by_contra hn
    exact hz (mul_left_cancel₀ hn (hh.trans (mul_one _).symm))

theorem scalar_cancel (A : Matrix ι ι k) (h : ∃ t : k, χ (t • A) ≠ 1) :
    ∑ t : kˣ, ∑ a : k, χ (((t : k)*a^2) • A) = 0 := by
  have he : ∑ t : k, ∑ a : k, χ ((t*a^2) • A) = (Fintype.card k : ℂ) := by
    rw [sum_comm]
    simp [scalar_sum χ A h]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (0 : k)] at he
  have hh : ∑ a : k, χ (((0:k)*a^2) • A) = (Fintype.card k : ℂ) := by simp
  rw [hh,add_eq_left] at he
  exact (Equiv.sum_comp unitsEquivNeZero
    (fun t : {x : k // x ≠ 0} => ∑ a : k, χ ((t.val*a^2) • A))).trans he

variable [Fintype ι]

theorem quotient_sum (odd : (2 : k) ≠ 0) (x : ι → k) (hx : x ∉ radical χ)
    (hd : finrank k (radical χ) + 1 = finrank k (ι → k)) (t : kˣ) :
    gauss (dilate χ t) = (Fintype.card (radical χ) : ℂ) *
      ∑ a : k, χ (((t : k)*a^2) • vecMulVec x x) := by
  let e := Equiv.ofBijective _ (combine_bijective χ x hx hd)
  rw [gauss,← e.sum_comp,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hh (u : radical χ) :
      quadratic (dilate χ t) (e (a,u)) = χ (((t : k)*a^2) • vecMulVec x x) := by
    have hu : u.val ∈ radical (dilate χ t) := by rw [radical_dilate]; exact u.property
    have hp : dilate χ t (polar (a • x) u.val) = 1 := by
      rw [polar,add_comm]
      exact hu _
    have hq := trivial_on_radical (dilate χ t) odd u.val hu
    unfold polar at hp
    change dilate χ t (vecMulVec (a • x + u.val) (a • x + u.val)) = _
    rw [add_vecMulVec,vecMulVec_add,vecMulVec_add,← add_assoc,add_assoc (vecMulVec (a • x) (a • x)),
      AddChar.map_add_eq_mul,hq,mul_one,AddChar.map_add_eq_mul,hp,mul_one]
    simp only [dilate,AddChar.coe_mk,vecMulVec_smul,smul_vecMulVec,smul_smul,pow_two]
  simp only [hh,sum_const,card_univ,nsmul_eq_mul]

theorem vanishing (odd : (2 : k) ≠ 0) (h : Frequency χ)
    (hd : finrank k (radical χ) + 1 = finrank k (ι → k)) : fourier χ = 0 := by
  obtain ⟨x,hx⟩ : ∃ x, x ∉ radical χ := by
    by_contra! hh
    exact proper χ odd h (eq_top_iff.mpr (fun x _ => hh x))
  have hs := scalar_cancel χ _ (detects_line χ x hx hd)
  have he := averaging χ
  simp only [quotient_sum χ odd x hx hd,← mul_sum,hs,mul_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

end Nilsson.Cone
end
