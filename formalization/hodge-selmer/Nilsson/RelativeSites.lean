module

public import Nilsson.RelativeJoint
public import Nilsson.RelativeWitness

/-!
Simultaneous first switches and all required Selmer digits. The
absolute residual comparison, the exponent bound on the source
and the injectivity input for representatives have been removed.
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

variable {J : Type} [DecidableEq J] [Fintype J] [Nonempty J] {I : J → Type}
  [∀ t, LinearOrder (I t)] [∀ t, Fintype (I t)] {L : ℕ}

def SiteSuccess (P : ∀ t, Plan (I t) (L+2)) : Prop :=
    ∃ n : ℕ, ∀ h ≥ n, ∀ (W : J → Type) [∀ t, AddCommGroup (W t)]
      [∀ t, Module F (W t)] [∀ t, Fintype (W t)],
      (∀ t, finrank F (W t) = Fintype.card (I t) + h) →
      ∀ Q : ∀ t, Source (Controls W) (W t), First Q →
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
      (∀ t i k hki A j, (E t i k hki).σ j (f A) = (Q t).rows.χ j A) →
      ∃ A, ∀ t, (P t).success (Y (f A) t)

theorem joint_sites (inverse : 0 < L → TensorInverse) (P : ∀ t, Plan (I t) (L+2)) :
    SiteSuccess P := by
  obtain ⟨n,hn⟩ := joint_relative inverse P
  refine ⟨max n 2,?_⟩
  intro h hh W _ _ _ dim Q hf R _ _ e he Places eval available
  obtain ⟨ω,hω⟩ := hn W (fun t => by rw [dim t]; omega) Q hf
  obtain ⟨g,hg⟩ := common_rows ω e he dim
  obtain ⟨p,hp⟩ := hg.primes eval available
  have ha : Across ω e (fun i => eval (p i)) := by simpa only [hp] using hg
  refine ⟨ω,p,ha,?_⟩
  intro S matchRows
  have H := ha.basis Q (fun t => hf.injective t (by rw [dim t]; omega)) S matchRows
  choose b hb using fun t => (H t).2
  refine ⟨fun t => (H t).1,b,hb,?_⟩
  intro B _ _ Y f
  exact hω B Y f (fun t => (S t).comparison (H t).1)

/-- Simultaneous prescription of the entire groups for targets killed by
four, with no external analytic estimate. -/
theorem four_sites (P : ∀ t, Plan (I t) (0+2)) : SiteSuccess P :=
  joint_sites (fun h => False.elim ((lt_irrefl 0) h)) P

end Nilsson.Hessian
