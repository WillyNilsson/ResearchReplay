module

public import Nilsson.CochainPrescription
public import Nilsson.LocalizationChoice
public import Nilsson.LocalSwitch

/-!
Select the common list of first switching primes after choosing the
high-rank tuples. For every compatible realization of these local places
the switched kernels have the required bases, and the remaining signed
family realizes the plans at a single control.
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

variable {J : Type} [DecidableEq J] {I W : J → Type}
  [∀ t, AddCommGroup (W t)] [∀ t, Module F (W t)]
  {h : ℕ} {R : Type} [AddCommGroup R] [Module F R]

/-- The selected components of the ambient functionals determine the
surviving basis in the actual kernel of the new differential. -/
theorem Across.basis {ω : Sample I W} {e : (∀ t, W t) →ₗ[F] R}
    {g : Fin h → R →ₗ[F] F} (a : Across ω e g)
    (Q : ∀ t, Source (Controls W) (W t)) (hw : ∀ t, Function.Injective (Q t).frame.w)
    (S : ∀ t, Sites (Q t).frame h)
    (matchRows : ∀ t x i, (S t).classes x i = onTwist e t (g i) x) (t : J) :
    Function.Surjective (S t).classes ∧
    ∃ b : Basis (I t) F (LinearMap.ker (S t).differential),
      ∀ i, (b i).val - (Q t).frame.w ((ω t).val i) ∈ (S t).aux := by
  have hs : Function.Surjective (S t).classes := by
    intro u
    obtain ⟨x,hx⟩ := a.onto t u
    exact ⟨x, funext fun i => (matchRows t x i).trans (hx i)⟩
  have hk : LinearMap.ker (S t).classes = Submodule.span F (Set.range (ω t).val) := by
    ext x
    rw [LinearMap.mem_ker, funext_iff, ← a.keep]
    simp only [matchRows, Pi.zero_apply]
  obtain ⟨E,hE⟩ := (S t).kernel_equiv hs (hw t)
  let L := E.trans (LinearEquiv.ofEq _ _ hk)
  let c := Basis.span (ω t).property
  refine ⟨hs,c.map L.symm,fun i => ?_⟩
  have he : (E (L.symm (c i))).val = (ω t).val i := by
    change (L (L.symm (c i))).val = _
    rw [L.apply_symm_apply]
    exact Basis.coe_span_apply (ω t).property i
  have hu := hE (L.symm (c i))
  rw [he] at hu
  exact hu

variable [Fintype J] [Nonempty J] [∀ t, LinearOrder (I t)] [∀ t, Fintype (I t)] {L : ℕ}

/-- The chosen primes exist for every common excess dimension h above
one threshold. Availability of one unused prime per nonzero functional
is sufficient. The local cochain input is quantified after selection. -/
theorem joint_switches (inverse : TensorInverse) (P : ∀ t, Plan (I t) (L+2)) :
    ∃ n : ℕ, ∀ h ≥ n, ∀ (W : J → Type) [∀ t, AddCommGroup (W t)]
      [∀ t, Module F (W t)] [∀ t, Fintype (W t)],
      (∀ t, finrank F (W t) = Fintype.card (I t) + h) →
      ∀ Q : ∀ t, Source (Controls W) (W t), First Q →
      (∀ t, Function.Injective (Q t).frame.w) →
      ∀ (R : Type) [AddCommGroup R] [Module F R] (e : (∀ t, W t) →ₗ[F] R),
      Function.Injective e → ∀ (Places : Type) (eval : Places → R →ₗ[F] F),
      (∀ a : R →ₗ[F] F, a ≠ 0 → ∃ p, eval p = a) →
      ∃ (ω : Sample I W) (p : Fin h ↪ Places), Across ω e (fun i => eval (p i)) ∧
      ∀ S : ∀ t, Sites (Q t).frame h,
      (∀ t x i, (S t).classes x i = onTwist e t (eval (p i)) x) →
      ∃ (hs : ∀ t, Function.Surjective (S t).classes)
        (b : ∀ t, Basis (I t) F (LinearMap.ker (S t).differential)),
      (∀ t i, (b t i).val - (Q t).frame.w ((ω t).val i) ∈ (S t).aux) ∧
      ∀ (B : Type) [Fintype B] [DecidableEq B]
        (Y : Bits B → ∀ t, Fiber (I t) (L+2)) (f : Controls W →ₗ[F] Bits B)
        (E : ∀ t i k, k < i → EntryData (Q t) ((S t).comparison (hs t)) L B
          ((ω t).val k) ((ω t).val i) (fun s => (Y s t).S.M k i)),
      (∀ t i k hki, (E t i k hki).Bounded) →
      (∀ t i k hki A j, (E t i k hki).σ j (f A) = (Q t).rows.χ j A) →
      (∀ A t i k hki, 0 < (P t).d i → ∃ ι : (Y (f A) t).R →+ (E t i k hki).Y,
        ι ((Y (f A) t).S.A (Data.e i)) = (E t i k hki).residual (f A)) →
      ∃ A, ∀ t, (P t).success (Y (f A) t) := by
  obtain ⟨n,hn⟩ := joint_signed inverse P
  refine ⟨n, ?_⟩
  intro h hh W _ _ _ dim Q hf hw R _ _ e he Places eval available
  obtain ⟨ω,hω⟩ := hn W (fun t => hh.trans (by rw [dim t]; omega)) Q hf
  obtain ⟨g,hg⟩ := common_rows ω e he dim
  obtain ⟨p,hp⟩ := hg.primes eval available
  have ha : Across ω e (fun i => eval (p i)) := by simpa only [hp] using hg
  refine ⟨ω,p,ha,?_⟩
  intro S matchRows
  have H := ha.basis Q hw S matchRows
  choose b hb using fun t => (H t).2
  refine ⟨fun t => (H t).1,b,hb,?_⟩
  intro B _ _ Y f
  exact hω B Y f (fun t => (S t).comparison (H t).1)

end Nilsson.Hessian

#print axioms Nilsson.Hessian.joint_switches
