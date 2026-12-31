module

public import Nilsson.Distribution
public import Nilsson.Deletion
import Mathlib.Tactic.Ring

/-! A distinguished inert coordinate (none) and all the remaining
coordinates (some i). The gauge quotient is the actual quotient by
the span of the all-ones vector over an arbitrary field. -/
@[expose] public section
noncomputable section
namespace Nilsson.Inert
open Module LinearMap Matrix

variable (k I : Type*) [Field k]

def diagonal : Submodule k (Option I → k) := k ∙ (1 : Option I → k)
abbrev Gauge := (Option I → k) ⧸ diagonal k I

def difference : (Option I → k) →ₗ[k] (I → k) where
  toFun x i := x (some i) - x none
  map_add' x y := by ext; simp; ring
  map_smul' t x := by ext; simp [mul_sub]

theorem difference_onto : Function.Surjective (difference k I) := by
  intro u
  exact ⟨fun o => Option.elim o 0 u, by ext i; change u i - 0 = u i; exact sub_zero _⟩

theorem mem_diagonal (x : Option I → k) :
    x ∈ diagonal k I ↔ ∀ i, x (some i) = x none := by
  rw [diagonal,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a,rfl⟩ i
    simp
  intro h
  refine ⟨x none,?_⟩
  ext i
  cases i <;> simp [h]

theorem ker_difference : ker (difference k I) = diagonal k I := by
  ext x
  rw [mem_diagonal,mem_ker]
  exact ⟨fun h i => sub_eq_zero.mp (congrFun h i),
    fun h => funext fun i => sub_eq_zero.mpr (h i)⟩

def anchor : Gauge k I ≃ₗ[k] (I → k) :=
  (Submodule.quotEquivOfEq _ _ (ker_difference k I).symm).trans
    ((difference k I).quotKerEquivOfSurjective (difference_onto k I))

theorem anchor_apply (x : Option I → k) (i : I) :
    anchor k I ((diagonal k I).mkQ x) i = x (some i) - x none := rfl

instance gaugeFinite [Finite I] [Finite k] : Finite (Gauge k I) :=
  Finite.of_injective _ (anchor k I).injective

theorem gauge_dim [Fintype I] : finrank k (Gauge k I) = Fintype.card I :=
  (anchor k I).finrank_eq.trans (Module.finrank_pi k)

variable {I} {ρ σ W : Type*}

def unpack (e : ρ × I ≃ σ) : (σ → k) ≃ Matrix ρ I k where
  toFun a := Matrix.of fun r i => a (e (r,i))
  invFun M j := M (e.symm j).1 (e.symm j).2
  left_inv a := by ext j; simp
  right_inv M := by ext r i; simp

variable [Fintype I] [DecidableEq I] [AddCommGroup W] [Module k W]
  (e : ρ × I ≃ σ) (w : (ρ → k) ≃ₗ[k] W)

def readout : (σ → k) ≃ (Gauge k I →ₗ[k] W) :=
  (unpack k e).trans (Matrix.toLin'.toEquiv.trans ((anchor k I).symm.arrowCongr w).toEquiv)

theorem readout_apply (a : σ → k) (x : Option I → k) :
    readout k e w a ((diagonal k I).mkQ x) =
      w (fun r => ∑ i, a (e (r,i)) * (x (some i) - x none)) := by
  change w (Matrix.toLin' (unpack k e a) (anchor k I ((diagonal k I).mkQ x))) = _
  rw [Matrix.toLin'_apply]
  apply congrArg w
  ext r
  rfl

end Nilsson.Inert
