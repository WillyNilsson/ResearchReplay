module

public import Nilsson.PreCutModel

/-!
Build the pre-switch source. Compare a control killing the relevant
vector with a translated origin where the first pairing vanishes.
The two four-lifts give the required inhomogeneous solution.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian

open Selmer Obstruction Module
open scoped Classical

variable {C V : Type} [AddCommGroup C] [Module F C] [AddCommGroup V] [Module F V]

attribute [local instance] OldPair.gg OldPair.qq OldPair.cc OldPair.div Rows.finite
  PreCut.gu PreCut.gz PreCut.gx PreCut.gy PreCut.mu PreCut.mz

namespace PreCut
variable (P : PreCut C V)

def step (A : C) : P.X →+ P.Y :=
  ∑ j, (P.rows.χ j A).val • P.H j

def direction (B A : C) := P.step (B+A) - P.step B

theorem op_reduction (A : C) (u : P.X) :
    P.modY (P.op A u) = P.D (P.modX u) := by
  rw [P.signed,AddMonoidHom.add_apply,nsmul_apply,reduce_even,P.reduction]

theorem step_reduction (A : C) (u : P.X) :
    P.modY (P.step A u) = P.rows.L A (P.modX u) :=
  reduce_sum _ _ _ _ P.coefficient (fun j => P.rows.χ j A) _

theorem direction_reduction (B A : C) (u : P.X) :
    P.modY (P.direction B A u) = P.rows.L A (P.modX u) := by
  rw [direction,AddMonoidHom.sub_apply,map_sub,step_reduction,step_reduction,map_add,
    LinearMap.add_apply,add_sub_cancel_left]

theorem shift (B A : C) :
    P.op (B+A) = P.op B + (2:ℕ) • P.direction B A := by
  rw [P.signed (B+A),P.signed B]
  unfold direction step
  rw [smul_sub]
  abel

def difference (A : C) := (P.family A).matrix - (P.family 0).matrix

theorem differential (A : C) (y x : V) :
    P.test y (P.rows.L A (P.w x)) = (P.difference A).val y x := by
  obtain ⟨u,r,hu,hr⟩ := P.seed x
  have he : P.op A u = (2:ℕ) • (r + P.step A u) := by
    rw [P.signed,AddMonoidHom.add_apply,nsmul_apply,hr,smul_add]
    rfl
  have e₀ := P.evaluation _ _ _ _ hu hr y
  have e := P.evaluation _ _ _ _ hu he y
  rw [OldPair.represents] at e₀ e
  have ez := (P.family 0).faithful e₀
  have ea := (P.family A).faithful e
  rw [map_add,step_reduction,hu,map_add,← ez] at ea
  change _ = (P.family A).matrix.val y x - (P.family 0).matrix.val y x
  rw [ea,add_sub_cancel_left]

def change : C →ₗ[F] ↥(AltSpace V) where
  toFun := P.difference
  map_add' a b := by
    apply Subtype.ext
    ext y x
    change (P.difference (a+b)).val y x = (P.difference a).val y x + (P.difference b).val y x
    rw [← differential,← differential,← differential,map_add,LinearMap.add_apply,map_add]
  map_smul' c a := by
    apply Subtype.ext
    ext y x
    change (P.difference (c • a)).val y x = c • (P.difference a).val y x
    rw [← differential,← differential,map_smul,LinearMap.smul_apply,map_smul]

theorem translate (B A : C) (y x : V) :
    (P.family (B+A)).matrix.val y x =
      (P.family B).matrix.val y x + P.test y (P.rows.L A (P.w x)) := by
  have h := P.differential (B+A) y x
  rw [map_add,LinearMap.add_apply,map_add,P.differential B] at h
  change ((P.family B).matrix.val y x - (P.family 0).matrix.val y x) + _ =
    (P.family (B+A)).matrix.val y x - (P.family 0).matrix.val y x at h
  rw [sub_add_eq_add_sub] at h
  exact (sub_left_inj.mp h).symm

theorem at_four (A : C) (x : V)
    (hx : ∀ y, (P.family A).matrix.val y x = 0) :
    ∃ (u : P.X) (r : P.Y), P.modX u = P.w x ∧ P.op A u = (4:ℕ) • r := by
  obtain ⟨z,hz⟩ := (P.family A).half x hx
  exact P.realizes A x z hz

theorem solve (B : C) (hB : (P.family B).matrix = 0) (A : C) (x : V)
    (h : ∀ y, P.test y (P.rows.L A (P.w x)) = 0) :
    P.rows.L A (P.w x) ∈ LinearMap.range P.D := by
  have hz (y) : (P.family B).matrix.val y x = 0 := by rw [hB]; rfl
  have hx (y) : (P.family (B+A)).matrix.val y x = 0 := by
    rw [P.translate,hz,h,add_zero]
  obtain ⟨u,r,hu,hr⟩ := P.at_four B x hz
  obtain ⟨v,s,hv,hs⟩ := P.at_four (B+A) x hx
  obtain ⟨a,ha⟩ := P.even (v-u) (by rw [map_sub,hv,hu,sub_self])
  rw [sub_eq_iff_eq_add',eq_comm] at ha
  rw [P.shift,← ha] at hs
  have he := edge P.modY P.cancel (P.op B) (P.direction B A) u a r s hr hs
  rw [P.op_reduction,P.direction_reduction,hu] at he
  exact ⟨-P.modX a,by rw [map_neg,he,neg_neg]⟩

end PreCut

end Nilsson.Hessian
