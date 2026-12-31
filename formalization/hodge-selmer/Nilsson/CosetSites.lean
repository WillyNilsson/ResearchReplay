module

public import Nilsson.CosetCount

/-!
Quantitative bit density for finite-exponent post-switch cochains.
The estimate is uniform in the size of the auxiliary bit set and
only charges for the dimensions chosen before it.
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

variable {J : Type} [DecidableEq J] [Fintype J] [Nonempty J] {I : J → Type}
  [∀ t, LinearOrder (I t)] [∀ t, Fintype (I t)] {L : ℕ}

def DenseSuccess (P : ∀ t, Plan (I t) (L+2)) : Prop :=
  ∃ n : ℕ, ∀ h ≥ n, ∀ (W : J → Type) [∀ t, AddCommGroup (W t)]
    [∀ t, Module F (W t)] [∀ t, Fintype (W t)],
    (∀ t, finrank F (W t) = Fintype.card (I t) + h) →
    ∀ (B : Type) [Fintype B] [DecidableEq B] (U : ∀ t, PreCut (Bits B) (W t))
      (s : Set (Bits B)), PreCut.Spans U s →
    ∃ (f : Controls W →ₗ[F] Bits B) (hf : ∀ A, PreCut.jointChange U (f A) = A),
    let Q := PreCut.sources U f hf
    ∀ (R : Type) [AddCommGroup R] [Module F R] (e : (∀ t, W t) →ₗ[F] R),
    Function.Injective e → ∀ (Places : Type) (eval : Places → R →ₗ[F] F),
    (∀ a : R →ₗ[F] F, a ≠ 0 → ∃ p, eval p = a) →
    ∃ (ω : Sample I W) (p : Fin h ↪ Places), Across ω e (fun i => eval (p i)) ∧
    ∀ S : ∀ t, Sites (Q t).frame h,
    (∀ t x i, (S t).classes x i = onTwist e t (eval (p i)) x) →
    ∃ (hs : ∀ t, Function.Surjective (S t).classes)
      (b : ∀ t, Basis (I t) F (LinearMap.ker (S t).differential)),
    (∀ t i, (b t i).val - (Q t).frame.w ((ω t).val i) ∈ (S t).aux) ∧
    ∀ (Y : Bits B → ∀ t, Fiber (I t) (L+2))
      (E : ∀ t i k, k < i → EntryData (Q t) ((S t).comparison (hs t)) L B
        ((ω t).val k) ((ω t).val i) (fun u => (Y u t).S.M k i)),
    (∀ t i k hki j, (E t i k hki).σ j = (U t).rows.χ j) →
    (∀ t i k hki, (E t i k hki).Bounded) →
    let good := fun c => ∀ t, (P t).success (Y c t)
    (∀ c, ∃ A, good (c + f A)) ∧
    2^Fintype.card B ≤ 2^(∑ t, (Fintype.card (I t) + h).choose 2) * Nat.card {c // good c}

omit [Nonempty J] in
theorem dense_of_success (P : ∀ t, Plan (I t) (L+2)) (h : BitSuccess P) :
    DenseSuccess P := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n,?_⟩
  intro h hh W _ _ _ dim B _ _ U s hs
  obtain ⟨f,hf,hR⟩ := hn h hh W dim B U s hs
  refine ⟨f,hf,?_⟩
  intro Q R _ _ e he Places eval available
  obtain ⟨ω,p,ha,hω⟩ := hR R e he Places eval available
  refine ⟨ω,p,ha,?_⟩
  intro S matchRows
  obtain ⟨surj,b,hb,hb'⟩ := hω S matchRows
  refine ⟨surj,b,hb,?_⟩
  intro Y E same bounded good
  have shift (c : Bits B) : ∃ A, good (c + f A) := by
    exact hb' (fun u => Y (c+u)) (fun t i k hki =>
      (E t i k hki).translate (bounded t i k hki) c) same
  refine ⟨shift,?_⟩
  simpa only [dim] using coset_count W f good shift

theorem joint_bit_density (inverse : 0 < L → TensorInverse) (P : ∀ t, Plan (I t) (L+2)) :
    DenseSuccess P := dense_of_success P (joint_bits inverse P)

theorem four_bit_density (P : ∀ t, Plan (I t) (0+2)) :
    DenseSuccess P := dense_of_success P (four_bits P)

end Nilsson.Hessian
