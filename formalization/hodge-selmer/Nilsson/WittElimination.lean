module

public import Nilsson.WittPolynomial

/-!
Signed elimination without any divisibility hypotheses on the input
columns. The D₀ inverse on the complementary block suffices for all
columns and all bit assignments, including at a moving radical.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian

open Obstruction Weighted

variable {B J X Y : Type*} [Fintype B] [DecidableEq B] [Fintype J]
  [AddCommGroup X] [AddCommGroup Y] {op : Bits B → X →+ Y}
  {σ : J → Bits B →ₗ[F] F} {H : J → X →+ Y}

theorem Signed.approximate (h : Signed op σ H) (inv : Y →+ X)
    (v : Bits B → X) (hv : ∀ s, v s = v 0 + inv ((op 0 - op s) (v s)))
    (n j : ℕ) :
    ∃ w : Bits B → X, Tested n w ∧ ∀ s, ∃ t, v s - w s = (2^j : ℕ) • t := by
  induction j with
  | zero =>
    exact ⟨fun _ => 0,fun _ => Good.const _,fun s => ⟨v s,by simp⟩⟩
  | succ j ih =>
    obtain ⟨w,hw,he⟩ := ih
    refine ⟨fun s => v 0 + inv ((op 0 - op s) (w s)),?_,fun s => ?_⟩
    · intro a
      have ht := (hw ((a.comp inv).comp (op 0))).sub (h.apply hw (a.comp inv))
      simp only [AddMonoidHom.sub_apply,map_add,map_sub]
      exact (Good.const _).add ht
    obtain ⟨t,ht⟩ := he s
    obtain ⟨z,hz⟩ := h.two s t
    refine ⟨inv z,?_⟩
    rw [hv s,add_sub_add_left_eq_sub,← map_sub,← map_sub,ht,map_nsmul,hz,map_nsmul,
      map_nsmul,smul_smul,pow_succ]
theorem Signed.eliminated_good (h : Signed op σ H)
    (inv : Y →+ X) (V : AddSubgroup X) (left : ∀ x ∈ V, inv (op 0 x) = x)
    (v : Bits B → X) (fixed : ∀ s, v s - v 0 ∈ V) (out : ∀ s, inv (op s (v s)) = 0)
    (n : ℕ) (τ : Y →+ R n) : Good (fun s => τ (op s (v s))) := by
  have hv (s) : v s = v 0 + inv ((op 0 - op s) (v s)) := by
    have e := left _ (fixed s)
    rw [map_sub,map_sub,out,sub_zero] at e
    rw [AddMonoidHom.sub_apply,map_sub,out,sub_zero,e,add_sub_cancel]
  obtain ⟨w,hw,he⟩ := h.approximate inv v hv n n
  convert h.apply hw τ using 1
  funext s
  apply sub_eq_zero.mp
  obtain ⟨t,ht⟩ := he s
  rw [← map_sub,← map_sub,ht,map_nsmul,map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul]

end Nilsson.Hessian
