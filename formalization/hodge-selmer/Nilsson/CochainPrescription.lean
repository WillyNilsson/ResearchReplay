module

public import Nilsson.CochainRealization
public import Nilsson.ShiftedEntry
public import Nilsson.HessianCoordinates

/-!
Prescribing the starting pairing and all later digits on the selected
subspaces. The initial parameter need not satisfy any pairing constraint.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian
open Obstruction Weighted Selmer Digits Module
open scoped Classical

attribute [local instance] Fiber.g Fiber.r Fiber.c Fiber.a
  Rows.finite Source.uGroup Source.zGroup Source.uModule Source.zModule
  Frame.uGroup Frame.zGroup Frame.uModule Frame.zModule
  EntryData.xGroup EntryData.yGroup

/-- An arbitrary strict upper triangle on an ordered independent tuple
extends to an alternating form on the whole space. -/
theorem extend_upper {I V : Type} [Fintype I] [LinearOrder I]
    [AddCommGroup V] [Module F V] (v : I → V) (hv : LinearIndependent F v) (a : I → I → F) :
    ∃ A : AltSpace V, ∀ i k, k < i → A.val (v k) (v i) = a k i := by
  choose c hc using fun i => ((Basis.span hv).coord i).exists_extend
  have he (i j : I) : c i (v j) = if j = i then 1 else 0 := by
    have e := DFunLike.congr_fun (hc i) ((Basis.span hv) j)
    simpa [LinearMap.comp_apply, Basis.coord_apply, Finsupp.single_apply, eq_comm] using e
  let b := fun i j => if i < j then a i j else 0
  let r : Form F V := ∑ i, ∑ j, b i j • rankOne (c i) (c j)
  have hr (k i : I) : r (v k) (v i) = if k < i then a k i else 0 := by
    have h (u w : I) : rankOne (c u) (c w) (v k) (v i) = c u (v k) * c w (v i) := rfl
    change r (v k) (v i) = b k i
    simp only [r, LinearMap.sum_apply, LinearMap.smul_apply, h, he, smul_eq_mul]
    simp [mul_ite]
  refine ⟨⟨r + r.flip, fun x => twice _⟩, fun i k hki => ?_⟩
  change r (v k) (v i) + r (v i) (v k) = _
  rw [hr, hr, ite_eq_left hki, ite_eq_right hki.not_gt, add_zero]

variable {J : Type} [Fintype J] [DecidableEq J] {I : J → Type} [∀ t, LinearOrder (I t)]
  [∀ t, Fintype (I t)] {L : ℕ}

/-- Simultaneous Selmer prescription from a full affine section, with
no hypotheses on the initial entries or on any mixed differences.
Every tested cochain entry uses the same controls. The conclusion
chooses a single joint control realizing all the prescribed groups. -/
theorem joint_signed (inverse : TensorInverse) (P : ∀ t, Plan (I t) (L+2)) :
    ∃ n : ℕ, ∀ (W : J → Type) [∀ t, AddCommGroup (W t)] [∀ t, Module F (W t)]
      [∀ t, Fintype (W t)], (∀ t, n ≤ finrank F (W t)) →
      ∀ Q : ∀ t, Source (Controls W) (W t), First Q →
      ∃ ω : Sample I W, ∀ (B : Type) [Fintype B] [DecidableEq B]
        (Y : Bits B → ∀ t, Fiber (I t) (L+2)) (f : Controls W →ₗ[F] Bits B)
        (T : ∀ t, Switch (Q t).frame)
        (E : ∀ t i k, k < i → EntryData (Q t) (T t) L B ((ω t).val k) ((ω t).val i)
          (fun s => (Y s t).S.M k i)),
      (∀ t i k h, (E t i k h).Bounded) →
      (∀ t i k h A j, (E t i k h).σ j (f A) = (Q t).rows.χ j A) →
      (∀ A t i k h, 0 < (P t).d i → ∃ ι : (Y (f A) t).R →+ (E t i k h).Y,
        ι ((Y (f A) t).S.A (Data.e i)) = (E t i k h).residual (f A)) →
      ∃ A, ∀ t, (P t).success (Y (f A) t) := by
  obtain ⟨n,hn⟩ := joint_cochains inverse P
  refine ⟨n, ?_⟩
  intro W _ _ _ dim Q hf
  obtain ⟨ω,hω⟩ := hn W dim Q hf
  refine ⟨ω, ?_⟩
  intro B _ _ Y f T E bounded aligned link
  choose A hA using fun t => extend_upper (ω t).val (ω t).property
    (fun k i => (↑((P t).entry k i) : F) - ↑((Y 0 t).S.M k i))
  have start (t : J) (i k : I t) (h : k < i) :
      (Y (f A) t).S.M k i ≡ (P t).entry k i [MOD 2] := by
    have e := (E t i k h).variation (f A) A (aligned t i k h A)
    rw [hf, hA t i k h, add_sub_cancel] at e
    exact (ZMod.natCast_eq_natCast_iff ..).mp e
  let D := allowed I W (fun t => (ω t).val)
  let Z := fun t i k h => (E t i k h).translate (bounded t i k h) (f A)
  obtain ⟨u,hu⟩ := hω B (fun s => Y (f A + s)) (f.comp D.subtype) T Z
    (fun t i k h a => aligned t i k h a.val)
    (by
      intro t i k h hi
      change ∃ ι : (Y (f A + 0) t).R →+ (E t i k h).Y,
        ι ((Y (f A + 0) t).S.A (Data.e i)) = (E t i k h).residual (f A + 0)
      rw [add_zero]
      exact link A t i k h hi)
    (by rw [add_zero]; exact start)
  refine ⟨A + u.val,?_⟩
  rw [map_add]
  exact hu

end Nilsson.Hessian

#print axioms Nilsson.Hessian.joint_signed
