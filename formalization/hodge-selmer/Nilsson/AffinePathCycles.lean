module

public import Nilsson.AffinePathReduction

/-!
Endpoint balance is defined in the coinvariants of the vertex group.
Every balanced path chain is homologous to a based loop cycle,
without assumptions on a presentation by relators.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine.Edge

variable {I L : Type*} [DecidableEq I] [Fintype I] [Fintype L] {s : ℕ}

variable (A : L → AffineMap I s) (τ : Fin s → ℝ)

theorem realMass_ends (p : Paths I) : realMass I (ends I p) = 0 := by
  induction p using label_induction with
  | hz => simp
  | ha x y hx hy => simp only [map_add,hx,hy,add_zero]
  | hl x d =>
    change realMass I (ends I (arc x.1 x.2 d)) = 0
    rw [ends_arc,map_sub,realMass_label,realMass_label,sub_self]

theorem realMass_transport (g : AffineMap I s) (Y : RealChain I) :
    realMass I (g.realTransport τ Y) = g.tangent (realMass I Y) := by
  induction Y using label_induction with
  | hz => simp
  | ha x y hx hy => simp only [map_add,hx,hy]
  | hl x d => rw [realTransport_label,realMass_label,realMass_label]

theorem represents_cycle {p : Paths I} {d : L → I → ℤ}
    (h : Represents A τ d p) : cycleCondition A d := by
  obtain ⟨Y,hy,hp⟩ := h
  have he := realMass_ends p
  rw [hp,realDemand_apply,map_sum] at he
  simp only [map_sub,realMass_transport,hy] at he
  unfold cycleCondition
  rw [← neg_eq_zero,← Finset.sum_neg_distrib]
  simpa only [neg_sub] using he

def DownCycle (p : Paths I) := ends I p ∈ LinearMap.range (realDemand A τ)

theorem represents_closed {p : Paths I} {d : L → I → ℤ}
    (h : Represents A τ d p) : DownCycle A τ p :=
  let ⟨Y,_,hp⟩ := h
  ⟨Y,hp.symm⟩

theorem based_cycle {d : L → I → ℤ} (h : cycleCondition A d) :
    DownCycle A τ (based A τ d) := ⟨_,(ends_based A τ h).symm⟩

theorem based_reduction (p : Paths I) :
    DownCycle A τ p ↔
      ∃ d : L → I → ℤ, cycleCondition A d ∧ p - based A τ d ∈ pathRelations A τ := by
  constructor
  · rintro ⟨Y,hY⟩
    let d := fun l => realMass I (Y l)
    have h : Represents A τ d p := ⟨Y,fun _ => rfl,hY.symm⟩
    have hc := represents_cycle A τ h
    exact ⟨d,hc,(represents_iff A τ hc p).mp h⟩
  rintro ⟨d,hc,hp⟩
  exact represents_closed A τ ((represents_iff A τ hc p).mpr hp)

theorem downCycle_smul {p : Paths I} (hp : DownCycle A τ p) (z : ℤ) :
    DownCycle A τ (z • p) := by
  unfold DownCycle
  rw [map_zsmul]
  exact Submodule.smul_mem _ _ hp

omit [DecidableEq I] in
theorem based_smul (d : L → I → ℤ) (z : ℤ) :
    based A τ (z • d) = z • based A τ d := by
  simp only [based,Pi.smul_apply,map_zsmul,Finset.smul_sum]

omit [DecidableEq I] in
theorem cycle_smul {d : L → I → ℤ} (h : cycleCondition A d) (z : ℤ) :
    cycleCondition A (z • d) := by
  simp only [cycleCondition,Pi.smul_apply,map_zsmul,← smul_sub,← Finset.smul_sum,
    show (∑ l, ((A l).tangent (d l) - d l)) = 0 from h,smul_zero]

end Nilsson.Affine.Edge
