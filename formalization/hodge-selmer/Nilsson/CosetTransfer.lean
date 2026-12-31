module

public import Nilsson.CosetSites
public import Nilsson.ShaBaseTransfer

/-!
A finite transfer statement allowing different bit families,
localizations, control sections and first-switch choices for every
starting curve. Collisions between different twists are permitted.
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

/-- The arithmetic realization of one starting curve. The first menu
index may be chosen after the switch places. It is fixed as the
auxiliary bits vary. -/
structure Pool (P : ∀ t, Plan (I t) (L+2)) (h : ℕ) (B M : Type)
    [Fintype B] [DecidableEq B] (ok : M → Bits B → Prop) where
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
    (∀ c, (∀ t, (P t).success (Y c t)) → ok m c)

attribute [local instance] Pool.wg Pool.wm Pool.wf Pool.rg Pool.rm

def cost (I : J → Type) [∀ t, Fintype (I t)] (h : ℕ) :=
  2 ^ (∑ t, (Fintype.card (I t) + h).choose 2)

def Counts (P : ∀ t, Plan (I t) (L+2)) :=
  ∃ n : ℕ, ∀ h ≥ n, ∀ (X Y B M : Type) [Finite X] [Finite Y]
    [Fintype B] [DecidableEq B] [Fintype M] [Nonempty M]
    (tw : X → M → Bits B → Y) (target : Y → Prop),
    (∀ m c, Function.Injective fun x => tw x m c) →
    (∀ x, Nonempty (Pool P h B M (fun m c => target (tw x m c)))) →
    Nat.card X ≤ (Fintype.card M * cost I h) * Nat.card {y // target y}

omit [Nonempty J] in
theorem counts_of_dense (P : ∀ t, Plan (I t) (L+2)) (h : DenseSuccess P) :
    Counts P := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n,?_⟩
  intro h hh X Y B M _ _ _ _ _ _ tw target inj model
  let g (x : X) (p : M × Bits B) := tw x p.1 p.2
  suffices hi : ∀ x, 1 * Fintype.card (M × Bits B) ≤
      (Fintype.card M * cost I h) * Nat.card {p // target (g x p)} by
    simpa only [one_mul] using ShaBase.aggregate g (fun p => inj _ _) (fun x p => target (g x p))
      target (fun _ _ h => h) 1 _ hi
  intro x
  obtain ⟨D⟩ := model x
  obtain ⟨f,hf,hR⟩ := hn h hh D.W D.dim B D.U D.s D.span
  obtain ⟨ω,p,ha,hω⟩ := hR D.R D.e D.inj D.Places D.eval D.available
  obtain ⟨S,hr,hs⟩ := D.after f hf ω p ha
  obtain ⟨surj,b,hb,hb'⟩ := hω S hr
  obtain ⟨Z,E,m,same,bounded,trans⟩ := hs surj b hb
  have hc := (hb' Z E same bounded).2
  have hi : Nat.card {c // ∀ t, (P t).success (Z c t)} ≤
      Nat.card {p // target (g x p)} := by
    apply Nat.card_le_card_of_injective (fun c => ⟨(m,c.val),trans c.val c.property⟩)
    intro a b e
    exact Subtype.ext (congrArg (fun z : {p // target (g x p)} => z.val.2) e)
  rw [one_mul,Fintype.card_prod,Fintype.card_fun,ZMod.card,mul_assoc]
  exact Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul_left _ hi))

theorem joint_counts (inverse : 0 < L → TensorInverse) (P : ∀ t, Plan (I t) (L+2)) :
    Counts P := counts_of_dense P (joint_bit_density inverse P)

theorem four_counts (P : ∀ t, Plan (I t) (0+2)) :
    Counts P := counts_of_dense P (four_bit_density P)

end Nilsson.Hessian
