module

public import Nilsson.RankMomentDraw
import Mathlib.Tactic.Linarith

/-! Row-space detection of all low-rank tests on the exact quotients.
This makes the rank-three criterion available for the stacked raw test. -/

@[expose] public section
noncomputable section
namespace Nilsson.Inert
open Module LinearMap Matrix Sampling
open scoped Classical
open Binary (F)

attribute [local instance] Draw.samples Draw.gv Draw.ga Draw.gw Draw.mv Draw.ma Draw.mw
  Draw.fv Draw.fa Draw.fw

variable {ι κ I ρ V B W Ω : Type} {X : Type*}
  [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module F V] [AddCommGroup B] [Module F B]
  [AddCommGroup W] [Module F W] [Finite V] [Finite W] [Fintype Ω]
  (M : Matrix ι κ F) (b : ι → F) (D : Finset κ)
  (e : ρ × I ≃ D) (w : (ρ → F) ≃ₗ[F] W) (s : System F I V B W)

def readLinear : (κ → F) →ₗ[F] (Gauge F I →ₗ[F] W) :=
  ((anchor F I).symm.arrowCongr w).toLinearMap.comp (Matrix.toLin'.toLinearMap.comp
    ({ toFun := fun z => Matrix.of (fun r i => z (e (r,i)).val)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (κ → F) →ₗ[F] Matrix ρ I F))

abbrev ReducedSource := ker s.fixed ⧸ ker s.p
abbrev ReducedTarget := W ⧸ forced s.p s.T

def rawReduced := (noise s.p s.T).comp (readLinear D e w)

variable {d : ℕ}

def tensorProbe (x : Fin d → ReducedSource s) (l : Fin d → Dual F (ReducedTarget s)) :
    Dual F (κ → F) :=
  ∑ j, (l j).comp ((LinearMap.applyₗ (R := F) (M := ReducedSource s)
    (M₂ := ReducedTarget s) (x j)).comp (rawReduced D e w s))

omit [Finite V] [Finite W] [Fintype κ] [DecidableEq κ] in
theorem tensorProbe_apply (x : Fin d → ReducedSource s) (l : Fin d → Dual F (ReducedTarget s))
    (z : κ → F) :
    tensorProbe D e w s x l z = Binary.tensorValue x l (rawReduced D e w s z) := by
  rw [tensorProbe,LinearMap.sum_apply]
  rfl

def TensorExclusion (d : ℕ) : Prop :=
  ∀ x : Fin d → ReducedSource s, ∀ l : Fin d → Dual F (ReducedTarget s),
    (∃ g, Binary.tensorValue x l g ≠ 0) →
      tensorProbe D e w s x l ∉ range M.mulVecLin.dualMap

omit [Finite V] [Finite W] in
theorem tensorExclusion_of_support (h : SupportBound M D) :
    TensorExclusion M D e w s d := by
  rintro x l ⟨g,hg⟩
  obtain ⟨u,hu⟩ := noise_surjective s.p s.T g
  obtain ⟨z,hz,he⟩ := solve_with_prescribed M D h 0 ((readout F e w).symm u)
  have hc : readLinear D e w z = u := by
    change readout F e w (fun j => z j.val) = u
    rw [funext he,Equiv.apply_symm_apply]
  rw [Binary.outside_iff]
  refine ⟨z,hz,?_⟩
  rw [tensorProbe_apply,rawReduced,LinearMap.comp_apply,hc,hu]
  exact hg

variable (a : Ω → Solutions M b) (mass : Ω → ℝ) (pos : ∀ t, 0 ≤ mass t)
  (label : Ω → X)

omit [Fintype ι] [DecidableEq κ] in
theorem raw_lowRank_iff (hp : 0 < ∑ t, mass t) (c : ℝ)
    (flat : Binary.push a mass = fun _ => c) :
    (draw M b D e w s a mass pos label).lowRank d 0 ↔ TensorExclusion M D e w s d := by
  change Binary.LowRank (fun t => rawReduced D e w s (a t).val) mass d 0 ↔ _
  unfold Binary.LowRank TensorExclusion
  refine forall_congr' fun x => forall_congr' fun l => forall_congr' fun _ => ?_
  have he := Binary.affine_cancel_iff M.mulVecLin b (tensorProbe D e w s x l) a mass hp c flat
  simp_rw [tensorProbe_apply] at he
  rw [abs_nonpos_iff]
  exact he

include pos in
omit [Fintype ι] [DecidableEq κ] in
theorem raw_two_sevenths (hp : 0 < ∑ t, mass t) (c : ℝ)
    (flat : Binary.push a mass = fun _ => c) (rows : TensorExclusion M D e w s 3)
    (feasible : finrank F (Defect.common s.p s.T) ≤ finrank F (ker s.fixed) - finrank F W) :
    2/7 * (∑ t, mass t) ≤ Sampling.mass mass (fun t => successful M b D e w s (a t)) := by
  let C := draw M b D e w s a mass pos (fun _ => ())
  have h := (raw_lowRank_iff M b D e w s a mass pos (fun _ => ()) hp c flat).mpr rows
  have he := C.two_sevenths h
  change 2/7 * (∑ t, mass t) ≤ Sampling.mass mass (fun t =>
    finrank F (range (s.T + (rawMap M b D e w (a t)).comp s.p)) = Defect.capacity s.p s.T) at he
  rw [(Defect.full_iff s.p s.T).mpr feasible] at he
  unfold successful test
  simp_rw [s.full_iff]
  exact he

end Nilsson.Inert
end
