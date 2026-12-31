module

public import Nilsson.RankOneSampleRow
import Mathlib.Tactic.Ring

/-! Raw constrained matrices. A restricted rank-one exclusion in the
row space suffices, even if the designated entries have no joint uniform law. -/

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

def probe (x : ker s.fixed) (l : Dual F W) : Dual F (κ → F) :=
  l.comp (w.toLinearMap.comp ({
    toFun := fun z r => ∑ i, z (e (r,i)).val *
      (s.inert x (some i) - s.inert x none)
    map_add' := by
      intro z y
      ext r
      simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
    map_smul' := by
      intro c z
      ext r
      simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc,RingHom.id_apply]
  } : (κ → F) →ₗ[F] (ρ → F)))

omit [Fintype ι] [DecidableEq κ] [Finite V] [Finite W] in
theorem probe_apply (x : ker s.fixed) (l : Dual F W) (z : Solutions M b) :
    probe D e w s x l z.val = l (rawMap M b D e w z (s.p x)) := by
  change _ = l (rawMap M b D e w z ((diagonal F I).mkQ (s.inert x)))
  rw [rawMap_apply]
  rfl

def RowExclusion : Prop :=
  ∀ x : ker s.fixed, s.p x ≠ 0 → ∀ l : Dual F W, l ≠ 0 →
    (∀ y : ker s.fixed, s.p y = 0 → l (s.T y) = 0) →
      probe D e w s x l ∉ range M.mulVecLin.dualMap

omit [Finite V] [Finite W] in
theorem rowExclusion_of_support (h : SupportBound M D) :
    RowExclusion M D e w s := by
  intro x hx l hl _
  obtain ⟨y,hy⟩ := surjective_of_ne_zero_of_finrank_eq_one (Module.finrank_self F) hl 1
  obtain ⟨d,hd⟩ := Module.Projective.exists_dual_eq_one F hx
  let u := d.smulRight y
  obtain ⟨z,hz,he⟩ := solve_with_prescribed M D h 0 ((readout F e w).symm u)
  have hc : rawMap M 0 D e w ⟨z,hz⟩ = u := by
    unfold rawMap
    change readout F e w (fun j => z j.val) = u
    rw [funext he,Equiv.apply_symm_apply]
  rw [Binary.outside_iff]
  refine ⟨z,hz,?_⟩
  have hp := probe_apply M 0 D e w s x l ⟨z,hz⟩
  rw [hc] at hp
  exact hp.trans_ne (by simp [u,hd,hy])

variable (a : Ω → Solutions M b) (mass : Ω → ℝ) (pos : ∀ t, 0 ≤ mass t)
  (label : Ω → X)

omit [Fintype ι] [DecidableEq κ] in
theorem raw_rankOne_iff (hp : 0 < ∑ t, mass t) (c : ℝ)
    (flat : Binary.push a mass = fun _ => c) :
    (draw M b D e w s a mass pos label).rankOneFlat ↔ RowExclusion M D e w s := by
  rw [Draw.rankOneFlat_iff]
  change (∀ x : ker s.fixed, s.p x ≠ 0 → ∀ l : Dual F W, l ≠ 0 →
    (∀ y : ker s.fixed, s.p y = 0 → l (s.T y) = 0) →
    ∑ t, mass t * Binary.sign (l (rawMap M b D e w (a t) (s.p x))) = 0) ↔ _
  unfold RowExclusion
  refine forall_congr' fun x => forall_congr' fun _ => forall_congr' fun l =>
    forall_congr' fun _ => forall_congr' fun _ => ?_
  have he := Binary.affine_cancel_iff M.mulVecLin b (probe D e w s x l) a mass hp c flat
  have hc (t : Ω) : probe D e w s x l (a t).val = l (rawMap M b D e w (a t) (s.p x)) :=
    probe_apply M b D e w s x l (a t)
  simp_rw [hc] at he
  exact he

include pos in
omit [Fintype ι] [DecidableEq κ] in
theorem raw_rankOne_bound (hp : 0 < ∑ t, mass t) (c : ℝ)
    (flat : Binary.push a mass = fun _ => c) (rows : RowExclusion M D e w s)
    (rigid : s.Rigid) (d : ℕ) (gap : d ≤ Nat.dist (finrank F (ker s.fixed)) (finrank F W)) :
    Sampling.mass mass (fun t => failed M b D e w s (a t)) ≤
      (1/2:ℝ)^d * ∑ t, mass t := by
  let label := fun _ : Ω => ()
  let C := draw M b D e w s a mass pos label
  have h : C.regular d := (regular_iff M b D e w s a mass pos label d).mpr ⟨rigid,gap⟩
  have hr := (raw_rankOne_iff M b D e w s a mass pos label hp c flat).mpr rows
  unfold failed test
  simp_rw [s.bad_iff]
  exact C.flat_bound d (C.accessible_of_regular d h) hr

end Nilsson.Inert
end
