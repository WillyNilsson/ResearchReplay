module

public import Nilsson.RelativeColumn
public import Nilsson.WittElimination

/-!
Translated weighted expansions by iteration at the original left
inverse. A finite source exponent is unnecessary, since the error is
tested in the finite scalar target.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian.EntryData

open Obstruction Weighted Selmer Digits Module
open scoped Classical

attribute [local instance] Fiber.g Fiber.r Fiber.c Fiber.a
  Rows.finite Source.uGroup Source.zGroup Source.uModule Source.zModule
  Frame.uGroup Frame.zGroup Frame.uModule Frame.zModule
  EntryData.xGroup EntryData.yGroup

variable {C W : Type} [AddCommGroup C] [Module F C] [AddCommGroup W] [Module F W]
  {Q : Source C W} {T : Switch Q.frame} {n : ℕ} {B : Type} {x y : W} {m : Bits B → ℕ}
    (P : EntryData Q T n B y x m)

variable {K : Type} [Fintype K] [DecidableEq K]

theorem translated_tests (c : Bits B) (f : Bits K →ₗ[F] Bits B) (k : ℕ) (τ : P.Y →+ R k) :
    Good (fun s => τ (P.residual (c+f s))) := by
  have hs : Signed (fun s => P.op (c+f s)) (fun j => (P.σ j).comp f)
      (fun j => changeSign (P.σ j c) (P.H j)) := by
    intro s
    simp only [map_zero,LinearMap.comp_apply]
    exact (P.signed.translate c) (f s)
  let v := fun s => P.lift (c+f s)
  let d := fun s => P.inv.comp (P.op 0 - P.op (c+f s))
  have hv (s) : v s = P.lift 0 + d s (v s) := by
    have e := P.left _ (P.fixed (c+f s))
    rw [map_sub,map_sub,P.eliminated,sub_zero] at e
    unfold v d
    rw [AddMonoidHom.comp_apply,AddMonoidHom.sub_apply,map_sub,P.eliminated,sub_zero,e,
      add_sub_cancel]
  have hw (j : ℕ) : ∃ w : Bits K → P.X,
      Tested k w ∧ ∀ s, ∃ t, v s - w s = (2^j : ℕ) • t := by
    induction j with
    | zero => exact ⟨fun _ => 0,fun _ => Good.const _,fun s => ⟨v s,by simp⟩⟩
    | succ j ih =>
      obtain ⟨w,hw,he⟩ := ih
      refine ⟨fun s => P.lift 0 + d s (w s),?_,fun s => ?_⟩
      · intro a
        have ht := (hw ((a.comp P.inv).comp (P.op 0))).sub
          (hs.apply hw (a.comp P.inv))
        simp only [d,AddMonoidHom.comp_apply,AddMonoidHom.sub_apply,map_add,map_sub]
        exact (Good.const _).add ht
      obtain ⟨t,ht⟩ := he s
      obtain ⟨z,hz⟩ := P.signed.two (c+f s) t
      refine ⟨P.inv z,?_⟩
      rw [hv s,add_sub_add_left_eq_sub,← map_sub,ht,map_nsmul]
      simp only [d,AddMonoidHom.comp_apply,hz,map_nsmul,smul_smul,pow_succ]
  obtain ⟨w,hw,he⟩ := hw k
  convert hs.apply hw τ using 1
  funext s
  apply sub_eq_zero.mp
  obtain ⟨t,ht⟩ := he s
  change τ (P.op (c+f s) (v s)) - τ (P.op (c+f s) (w s)) = 0
  rw [← map_sub,← map_sub,ht,map_nsmul,map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul]

include P in
theorem affine_good (c : Bits B) (f : Bits K →ₗ[F] Bits B) :
    Good (fun s => (↑(2 * m (c+f s)) : R (n+3))) := by
  convert P.translated_tests c f _ P.τ using 1
  funext s
  rw [Nat.cast_mul,Nat.cast_ofNat,P.output]
  rfl

variable [Fintype B] [DecidableEq B]

include P in
theorem mixed_shift (c a b : Bits B) :
    (↑(m (c+(a+b)) / 2) : F) - ↑(m (c+a) / 2) - (↑(m (c+b) / 2) - ↑(m c / 2)) =
      (↑(m (a+b) / 2) : F) - ↑(m a / 2) - (↑(m b / 2) - ↑(m 0 / 2)) := by
  have hg : Good (fun s => (↑(2 * m s) : R 3)) := by
    convert P.translated_tests 0 (LinearMap.id : Bits B →ₗ[F] Bits B) 3 ((low n).toAddMonoidHom.comp P.τ) using 1
    funext s
    change (↑(2 * m s) : R 3) = (low n) (P.τ (P.op (0+s) (P.lift (0+s))))
    rw [zero_add,← P.output,map_mul,map_ofNat,map_natCast,Nat.cast_mul,Nat.cast_ofNat]
  obtain ⟨Q,hQ,h⟩ := next_quadratic m hg
  have hp := BitPoly.of_coordinates Q hQ
  have he := congrArg (fun D : Bits B →ₗ[F] F => D b) (map_add (polar hp) c a)
  change polar hp (c+a) b = polar hp c b + polar hp a b at he
  simp only [polar_apply,fwdDiff,Int.cast_sub,zero_add,← add_assoc] at he
  simp only [h,← add_assoc]
  rw [← sub_eq_iff_eq_add',sub_sub_sub_cancel_right] at he
  exact he

end Nilsson.Hessian.EntryData
