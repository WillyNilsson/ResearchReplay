module

public import Nilsson.CosetResult
public import Nilsson.TargetPoints

/-!
Transfer from pre-switch data to observations of point groups and
primary quotients. The arithmetic comparison data do not name a target.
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


attribute [local instance] OldPair.gg OldPair.qq OldPair.cc OldPair.div Rows.finite
  PreCut.gu PreCut.gz PreCut.gx PreCut.gy PreCut.mu PreCut.mz


attribute [local instance] Model.ord Model.fin

variable {J : Type} [DecidableEq J] [Fintype J] [Nonempty J] {L h : ℕ}

structure ObservedPool (I : J → Type) [∀ t, LinearOrder (I t)] [∀ t, Fintype (I t)] (L h : ℕ) (B M : Type)
    [Fintype B] [DecidableEq B] (A : M → Bits B → J → Observation) where
  W : J → Type
  [wg : ∀ t, AddCommGroup (W t)]
  [wm : ∀ t, Module F (W t)]
  [wf : ∀ t, Fintype (W t)]
  dim : ∀ t, finrank F (W t) = Fintype.card (I t) + h
  U : ∀ t, PreCut (Bits B) (W t)
  s : Set (Bits B)
  span : PreCut.Spans U s
  R : Type
  [rg : AddCommGroup R]
  [rm : Module F R]
  e : (∀ t, W t) →ₗ[F] R
  inj : Function.Injective e
  Places : Type
  eval : Places → R →ₗ[F] F
  available : ∀ a : R →ₗ[F] F, a ≠ 0 → ∃ p, eval p = a
  after : ∀ (f : Controls W →ₗ[F] Bits B) (hf : ∀ A, PreCut.jointChange U (f A) = A),
    let Q := PreCut.sources U f hf
    ∀ (ω : Sample I W) (p : Fin h ↪ Places), Across ω e (fun i => eval (p i)) →
    ∃ S : ∀ t, Sites (Q t).frame h,
    (∀ t x i, (S t).classes x i = onTwist e t (eval (p i)) x) ∧
    ∀ (hs : ∀ t, Function.Surjective (S t).classes)
      (b : ∀ t, Basis (I t) F (LinearMap.ker (S t).differential)),
    (∀ t i, (b t i).val - (Q t).frame.w ((ω t).val i) ∈ (S t).aux) →
    ∃ (Y : Bits B → ∀ t, Fiber (I t) (L+2))
      (E : ∀ t i k, k < i → EntryData (Q t) ((S t).comparison (hs t)) L B
        ((ω t).val k) ((ω t).val i) (fun u => (Y u t).S.M k i)) (m : M),
    (∀ t i k hki j, (E t i k hki).σ j = (U t).rows.χ j) ∧
    (∀ t i k hki, (E t i k hki).Bounded) ∧
    (∀ c t, Nonempty (Identification (A m c t) (Y c t)))

attribute [local instance] ObservedPool.wg ObservedPool.wm ObservedPool.wf
  ObservedPool.rg ObservedPool.rm

variable {B M : Type} [Fintype B] [DecidableEq B] {A : M → Bits B → J → Observation}
  {G : J → Type} [∀ t, AddCommGroup (G t)]

def ObservedPool.pool (T : ∀ t, Model (G t) (L+2))
    (D : ObservedPool (fun t => (T t).I) L h B M A) :
    Pool (fun t => (T t).plan) h B M (fun m c => ∀ t, (A m c t).goal (G t)) where
  W := D.W
  dim := D.dim
  U := D.U
  s := D.s
  span := D.span
  R := D.R
  e := D.e
  inj := D.inj
  Places := D.Places
  eval := D.eval
  available := D.available
  after f hf ω p ha := by
    obtain ⟨S,hr,hs⟩ := D.after f hf ω p ha
    refine ⟨S,hr,fun surj b hb => ?_⟩
    obtain ⟨Y,E,m,hσ,bd,ht⟩ := hs surj b hb
    refine ⟨Y,E,m,hσ,bd,fun c hc t => ?_⟩
    obtain ⟨ι⟩ := ht c t
    exact observe (T t) ι (hc t)

end Nilsson.Hessian
