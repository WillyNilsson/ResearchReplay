module

public import Nilsson.PreCutSource

/-!
A spanning list of measured first-pairing differences gives a common
section for all twists. The pre-switch source and its first variation
are constructed from that section.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian

open Selmer Obstruction Module
open scoped Classical

variable {J : Type} {W : J → Type} [∀ t, AddCommGroup (W t)] [∀ t, Module F (W t)]
  {t : J}

attribute [local instance] OldPair.gg OldPair.qq OldPair.cc OldPair.div Rows.finite
  PreCut.gu PreCut.gz PreCut.gx PreCut.gy PreCut.mu PreCut.mz

variable {C : Type} [AddCommGroup C] [Module F C]

def Rows.pull {U Z : Type} [AddCommGroup U] [AddCommGroup Z] [Module F U] [Module F Z]
    (R : Rows C U Z) (f : Controls W →ₗ[F] C) : Rows (Controls W) U Z where
  J := R.J
  χ j := (R.χ j).comp f
  H := R.H

def PreCut.source (P : PreCut C (W t)) (f : Controls W →ₗ[F] C)
    (B : C) (hB : (P.family B).matrix = 0) : Source (Controls W) (W t) where
  U := P.U
  Z := P.Z
  rows := P.rows.pull f
  D := P.D
  w := P.w
  test := P.test
  kernel := P.kernel
  exact := P.exact
  liftable A := P.solve B hB (f A)

namespace PreCut
variable (P : ∀ t, PreCut C (W t))

def jointChange : C →ₗ[F] Controls W := LinearMap.pi fun t => (P t).change

def Spans (s : Set C) : Prop :=
  Submodule.span F (Set.range fun a : s => fun t =>
    ((P t).family a.val).matrix - ((P t).family 0).matrix) = ⊤

theorem section_exists {s : Set C} (h : Spans P s) :
    ∃ f : Controls W →ₗ[F] C, ∀ A, jointChange P (f A) = A := by
  have he : Submodule.span F (Set.range fun a : s => jointChange P a.val) ≤
      LinearMap.range (jointChange P) := by
    rw [Submodule.span_le]
    rintro _ ⟨a,rfl⟩
    exact ⟨a.val,rfl⟩
  have h' : Submodule.span F (Set.range fun a : s => jointChange P a.val) = ⊤ := h
  rw [h'] at he
  obtain ⟨f,hf⟩ := (jointChange P).exists_rightInverse_of_surjective
    (top_unique he)
  exact ⟨f,fun A => DFunLike.congr_fun hf A⟩

variable (f : Controls W →ₗ[F] C) (hf : ∀ A, jointChange P (f A) = A)

def offset : Controls W := fun t => ((P t).family 0).matrix

include hf in
theorem offset_zero (t : J) : ((P t).family (f (-offset P))).matrix = 0 := by
  have he := congrFun (hf (-offset P)) t
  change ((P t).family (f (-offset P))).matrix - ((P t).family 0).matrix =
    - ((P t).family 0).matrix at he
  exact sub_eq_iff_eq_add.mp he |>.trans (neg_add_cancel _)

def sources (t : J) := (P t).source f (f (-offset P)) (offset_zero P f hf t)

include hf in
theorem first : First (sources P f hf) := by
  intro t A y x
  change (P t).test y ((P t).rows.L (f A) ((P t).w x)) = _
  rw [differential]
  change ((jointChange P (f A)) t).val y x = _
  rw [hf]

end PreCut
end Nilsson.Hessian
