module

public import Nilsson.LengthsObserved
public import Nilsson.LengthsFull

/-!
Prescribing coranks zero or one and finite paired quotients
simultaneously from any admissible arithmetic pool.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian

open Obstruction Weighted Selmer Digits Module Lengths
open scoped Classical

attribute [local instance] Fiber.g Fiber.r Fiber.c Fiber.a
  Rows.finite Source.uGroup Source.zGroup Source.uModule Source.zModule
  Frame.uGroup Frame.zGroup Frame.uModule Frame.zModule
  EntryData.xGroup EntryData.yGroup


attribute [local instance] OldPair.gg OldPair.qq OldPair.cc OldPair.div Rows.finite
  PreCut.gu PreCut.gz PreCut.gx PreCut.gy PreCut.mu PreCut.mz


attribute [local instance] Record.h Record.g Record.finite

variable {J : Type} [DecidableEq J] [Fintype J] [Nonempty J] {L h : ℕ}

structure RecordedPool (I : J → Type) [∀ t, LinearOrder (I t)] [∀ t, Fintype (I t)] (L h : ℕ) (B M : Type)
    [Fintype B] [DecidableEq B] (A : M → Bits B → J → Record) where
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
    (∀ c t, Nonempty (Comparison (A m c t) (Y c t)))

attribute [local instance] RecordedPool.wg RecordedPool.wm RecordedPool.wf
  RecordedPool.rg RecordedPool.rm

abbrev WithFinal (G : J → Type) [∀ t, AddCommGroup (G t)] (c : J → ℕ) :=
  fun t => Extended (Coords G t) (c t)

variable (G : J → Type) [∀ t, AddCommGroup (G t)] [∀ t, Finite (G t)] (c : J → ℕ)

def QuotientCounts (L : ℕ) :=
  ∃ n : ℕ, ∀ h ≥ n, ∀ (X Y B M : Type) [Finite X] [Finite Y]
    [Fintype B] [DecidableEq B] [Fintype M] [Nonempty M]
    (tw : X → M → Bits B → Y) (A : Y → J → Record),
    (∀ m u, Function.Injective fun x => tw x m u) →
    (∀ x, Nonempty (RecordedPool (WithFinal G c) L h B M (fun m u => A (tw x m u)))) →
    Nat.card X ≤ (Fintype.card M * cost (WithFinal G c) h) *
      Nat.card {y // ∀ t, attains (A y t) (G t) (c t)}

theorem quotient_counts (hc : ∀ t, c t ≤ 1) (hk : ∀ t, ∀ x : G t, (2^(L+2) : ℕ) • x = 0) :
    QuotientCounts G c L := by
  choose P hP using fun t => plan_exists (G t) _ (hk t)
  let I := WithFinal G c
  obtain ⟨n,hn⟩ := full_relative I L
  refine ⟨max n 2,?_⟩
  intro h hh X Y B M _ _ _ _ _ _ tw A inj model
  let g (x : X) (p : M × Bits B) := tw x p.1 p.2
  let target (y : Y) := ∀ t, attains (A y t) (G t) (c t)
  suffices hi : ∀ x, 1 * Fintype.card (M × Bits B) ≤
      (Fintype.card M * cost I h) * Nat.card {p // target (g x p)} by
    simpa only [one_mul] using ShaBase.aggregate g (fun p => inj _ _) (fun x p => target (g x p))
      target (fun _ _ h => h) 1 _ hi
  intro x
  obtain ⟨D⟩ := model x
  obtain ⟨f,hf⟩ := PreCut.section_exists D.U D.span
  let Q := PreCut.sources D.U f hf
  have first := PreCut.first D.U f hf
  have dim (t : J) : finrank F (D.W t) = Fintype.card (I t) + h := D.dim t
  obtain ⟨ω,hω⟩ := hn D.W (fun t => by rw [dim t]; omega) Q first
  obtain ⟨r,hr⟩ := common_rows ω D.e D.inj dim
  obtain ⟨p,hp⟩ := hr.primes D.eval D.available
  have ha : Across ω D.e (fun i => D.eval (p i)) := by simpa only [hp] using hr
  obtain ⟨S,matchRows,hs⟩ := D.after f hf ω p ha
  have H := ha.basis Q (fun t => first.injective t (by rw [dim t]; omega)) S matchRows
  choose b hb using fun t => (H t).2
  obtain ⟨Z,E,m,same,bounded,idn⟩ := hs (fun t => (H t).1) b hb
  let good := fun u => target (tw x m u)
  have shift (u : Bits B) : ∃ a, good (u + f a) := by
    obtain ⟨a,hs⟩ := hω B (fun v => Z (u+v)) f (fun t => (S t).comparison (H t).1)
      (fun t i k hki => (E t i k hki).translate (bounded t i k hki) u)
      (fun t i k hki a j => DFunLike.congr_fun (same t i k hki j) (f a))
      (fun t => strict (P t) (c t))
    exact ⟨a,fun t => attains_of_upper _ (P t) (c t) (hc t) _ (idn _ t).some _ (hP t).some (hs t)⟩
  have hc' : 2^Fintype.card B ≤ cost I h * Nat.card {u // good u} := by
    simpa only [dim,cost] using coset_count D.W f good shift
  have hi : Nat.card {u // good u} ≤ Nat.card {p // target (g x p)} := by
    apply Nat.card_le_card_of_injective (fun u => ⟨(m,u.val),u.property⟩)
    intro a b e
    exact Subtype.ext (congrArg (fun z : {p // target (g x p)} => z.val.2) e)
  rw [one_mul,Fintype.card_prod,Fintype.card_fun,ZMod.card,mul_assoc]
  exact Nat.mul_le_mul_left _ (hc'.trans (Nat.mul_le_mul_left _ hi))

end Nilsson.Hessian
