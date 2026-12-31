module

public import Nilsson.WeightedBridge
public import Nilsson.CochainWeights

/-!
At precision eight a twice-tested entry always has affine low bit
and quadratic next bit. No fixed-radical hypothesis is needed.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian

open Obstruction Weighted MvPolynomial

variable {B : Type} [Fintype B] [DecidableEq B]

omit [Fintype B] [DecidableEq B] in
theorem affine_head (m : Bits B → ℕ)
    (h : Good (fun s => (↑(2 * m s) : R 3))) :
    ∃ p : MvPolynomial B ℤ, p.totalDegree ≤ 1 ∧
      ∀ s, (2 : ZMod 4) * ↑(m s) = ↑(eval (liftBits s) p) := by
  obtain ⟨P,hP,he⟩ := h
  refine ⟨P 0 + C 2 * P 1, (totalDegree_add _ _).trans (max_le
    ((hP 0 (by decide)).trans (by decide))
    ((totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; exact hP 1 (by decide)))),?_⟩
  let π : R 3 →+* ZMod 4 := ZMod.castHom (show 4 ∣ 2^3 by decide) _
  intro s
  have hh := congrArg π (he s)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
    term,map_add,map_mul,map_intCast,map_natCast,Nat.cast_mul,Nat.cast_ofNat,map_ofNat,
    map_pow,pow_zero,pow_one,one_mul,show (2 : ZMod 4)^2 = 0 by decide,zero_mul,add_zero] at hh
  simpa only [map_add,map_mul,eval_C,Int.cast_add,Int.cast_mul,Int.cast_ofNat] using hh

def firstChange (m : Bits B → ℕ) : Bits B →ₗ[F] F :=
  ∑ i, ((m (Pi.single i 1) : F) - ↑(m 0)) • LinearMap.proj i

theorem affine_first (m : Bits B → ℕ) (h : Good (fun s => (↑(2 * m s) : R 3))) (s : Bits B) :
    (m s : F) = ↑(m 0) + firstChange m s := by
  obtain ⟨p,hp,he⟩ := affine_head m h
  let a := (m 0 : ℤ) + ∑ i, ((m (Pi.single i 1) : ℤ) - ↑(m 0)) * liftBits s i
  have hh : (2 * (m s : ℤ)) ≡ 2 * a [ZMOD 4] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ 4).mp
    rw [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,he,affine_bits p hp s]
    simp only [a,Int.cast_add,Int.cast_sum,Int.cast_mul,Int.cast_sub,Int.cast_ofNat,
      Int.cast_natCast,← he,mul_add,mul_sub,Finset.mul_sum,← mul_assoc]
  have hb : ((m s : ℤ) : F) = ↑a := by
    rw [ZMod.intCast_eq_intCast_iff]
    unfold Int.ModEq at *
    omega
  simpa only [a,firstChange,Int.cast_add,Int.cast_sum,Int.cast_mul,Int.cast_sub,
    liftBits,Int.cast_natCast,ZMod.natCast_zmod_val,LinearMap.sum_apply,
    LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul] using hb


theorem low_good (m : Bits B → ℕ) (h : Good (fun s => (↑(2 * m s) : R 3))) :
    Good (fun s => factor 3 (m s : F)) := by
  let c := factor 3 (m 0 : F)
  let d := fun s => factor 3 (firstChange m s)
  have hc : Good (fun _ : Bits B => c) := Good.const _
  have hd : Good d := factor_good _
  convert (hc.add hd).sub (hc.mul hd) using 1
  funext s
  rw [affine_first m h s,factor_add]

theorem next_quadratic (m : Bits B → ℕ) (h : Good (fun s => (↑(2 * m s) : R 3))) :
    ∃ Q : MvPolynomial B ℤ, Q.totalDegree ≤ 2 ∧
      ∀ s, (↑(m s / 2) : F) = ↑(eval (liftBits s) Q) := by
  let g := fun s => 2 * (m s / 2)
  have hg : Good (fun s => (↑(2 * g s) : R 3)) := by
    convert h.sub (low_good m h) using 1
    funext s
    have he : 2 * m s = 2 * g s + 2 * (m s % 2) := by unfold g; omega
    rw [factor,ZMod.val_natCast,he,Nat.cast_add,Nat.cast_mul 2 (m s % 2),
      Nat.cast_ofNat,add_sub_cancel_right]
  obtain ⟨Q,hQ,_,he⟩ := selected_entry (n := 0) g hg (fun s => dvd_mul_right _ _)
  refine ⟨Q 0,hQ 0 le_rfl,fun s => ?_⟩
  have he' : g s / 2 = m s / 2 := by unfold g; omega
  rw [← he',he]

end Nilsson.Hessian
