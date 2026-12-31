module

public import Nilsson.AffineRetraction

/-!
Transport and development of integral vertex chains at arbitrary real
positions, including compatibility with the retraction.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine.Edge

variable {I L : Type*} [DecidableEq I] [Fintype I] [Fintype L] {s : ℕ}

def realMass (I : Type*) [DecidableEq I] : RealChain I →ₗ[ℤ] (I → ℤ) :=
  extendLabels fun _ => LinearMap.id

def AffineMap.realTransport (A : AffineMap I s) (τ : Fin s → ℝ) :
    RealChain I →ₗ[ℤ] RealChain I :=
  extendLabels fun x => (label (A.move τ x)).comp A.tangent

def developChain (τ : Fin s → ℝ) : Formal I s →ₗ[ℤ] RealChain I :=
  extendLabels fun P => label (develop τ P)

def shrinkChain (r : ℝ →ₗ[ℚ] Param s) : RealChain I →ₗ[ℤ] Formal I s :=
  extendLabels fun x => label (shrink r x)

theorem realMass_label (x : Place I) (d : I → ℤ) : realMass I (label x d) = d := by
  rw [realMass,extend_label,LinearMap.id_apply]

theorem develop_label (τ : Fin s → ℝ) (P : Point I s) (d : I → ℤ) :
    developChain τ (label P d) = label (develop τ P) d := extend_label _ _ _

theorem shrink_label (r : ℝ →ₗ[ℚ] Param s) (x : Place I) (d : I → ℤ) :
    shrinkChain r (label x d) = label (shrink r x) d := extend_label _ _ _

theorem realTransport_label (A : AffineMap I s) (τ : Fin s → ℝ) (x : Place I) (d : I → ℤ) :
    A.realTransport τ (label x d) = label (A.move τ x) (A.tangent d) := by
  rw [AffineMap.realTransport,extend_label,LinearMap.comp_apply]

theorem develop_mass (τ : Fin s → ℝ) (y : Formal I s) :
    realMass I (developChain τ y) = mass I s y := by
  induction y using label_induction with
  | hz => simp
  | ha x y hx hy => simp only [map_add,hx,hy]
  | hl x d => rw [develop_label,realMass_label,mass_label]

theorem shrink_mass (r : ℝ →ₗ[ℚ] Param s) (y : RealChain I) :
    mass I s (shrinkChain r y) = realMass I y := by
  induction y using label_induction with
  | hz => simp
  | ha x y hx hy => simp only [map_add,hx,hy]
  | hl x d => rw [shrink_label,realMass_label,mass_label]

theorem develop_transport (A : AffineMap I s) (τ : Fin s → ℝ) (y : Formal I s) :
    developChain τ (A.transport y) = A.realTransport τ (developChain τ y) := by
  induction y using label_induction with
  | hz => simp
  | ha x y hx hy => simp only [map_add,hx,hy]
  | hl x d =>
    rw [develop_label,realTransport_label,move_develop,AffineMap.transport_label,develop_label]

theorem shrink_transport (A : AffineMap I s) {τ : Fin s → ℝ} {r : ℝ →ₗ[ℚ] Param s}
    (hr : ∀ a, r (evaluate τ a) = a) (y : RealChain I) :
    shrinkChain r (A.realTransport τ y) = A.transport (shrinkChain r y) := by
  induction y using label_induction with
  | hz => simp
  | ha x y hx hy => simp only [map_add,hx,hy]
  | hl x d =>
    rw [realTransport_label,shrink_label,shrink_move A hr,shrink_label,AffineMap.transport_label]

def realDemand (A : L → AffineMap I s) (τ : Fin s → ℝ) :
    (L → RealChain I) →ₗ[ℤ] RealChain I :=
  ∑ l, (LinearMap.id - (A l).realTransport τ).comp (LinearMap.proj l)

theorem realDemand_apply (A : L → AffineMap I s) (τ : Fin s → ℝ) (Y : L → RealChain I) :
    realDemand A τ Y = ∑ l, (Y l - (A l).realTransport τ (Y l)) := by
  simp [realDemand,LinearMap.sum_apply]

theorem develop_demand (A : L → AffineMap I s) (τ : Fin s → ℝ) (Y : L → Formal I s) :
    developChain τ (demand A Y) = realDemand A τ (fun l => developChain τ (Y l)) := by
  simp only [realDemand_apply,demand,map_sum,map_sub,develop_transport]

theorem shrink_demand (A : L → AffineMap I s) {τ : Fin s → ℝ} {r : ℝ →ₗ[ℚ] Param s}
    (hr : ∀ a, r (evaluate τ a) = a) (Y : L → RealChain I) :
    shrinkChain r (realDemand A τ Y) = demand A (fun l => shrinkChain r (Y l)) := by
  simp only [realDemand_apply,demand,map_sum,map_sub,shrink_transport _ hr]

end Nilsson.Affine.Edge
