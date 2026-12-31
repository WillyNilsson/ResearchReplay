module

public import Nilsson.LengthsPool

/-!
Finite record counts give a positive lower proportion under
arithmetic height and realization assumptions.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian

open Filter Selmer Obstruction Weighted Lengths

structure Scheme (J : Type) where
  Y : ℝ → Type
  [finite : ∀ x, Finite (Y x)]
  total : ℝ → ℕ
  positive : ∀ᶠ x in atTop, 0 < total x
  upper : ∀ᶠ x in atTop, Nat.card (Y x) ≤ total x
  A : ∀ x, Y x → J → Record

attribute [local instance] Scheme.finite Record.h Record.g Record.finite

variable {J : Type} [DecidableEq J] [Fintype J] [Nonempty J] {L : ℕ}

def Holds (S : Scheme J) (p : J → Record → Prop) :=
  0 < proportion (fun x => Nat.card {y // ∀ t, p t (S.A x y t)}) S.total

def Available (S : Scheme J) (d c : J → ℕ) (L : ℕ) :=
  ∀ n : ℕ, ∃ h ≥ n, ∃ (X : ℝ → Type) (_ : ∀ x, Finite (X x))
    (B M : Type) (_ : Fintype B) (_ : DecidableEq B) (_ : Fintype M) (_ : Nonempty M)
    (K D : ℝ), 0 < K ∧ 0 < D ∧
    (∀ᶠ x in atTop, (S.total (x*K) : ℝ) ≤ D * S.total x) ∧
    0 < proportion (fun x => Nat.card (X x)) S.total ∧
    (∀ᶠ x in atTop, ∃ tw : X x → M → Bits B → S.Y (x*K),
      (∀ m u, Function.Injective fun a => tw a m u) ∧
      (∀ a, Nonempty (RecordedPool (fun t => Extended (Fin (d t)) (c t)) L h B M
        (fun m u => S.A (x*K) (tw a m u)))))

variable (G : J → Type) [∀ t, AddCommGroup (G t)] [∀ t, Finite (G t)] (c : J → ℕ)
    (S : Scheme J)

theorem quotient_proportion (hc : ∀ t, c t ≤ 1) (hk : ∀ t, ∀ x : G t, (2^(L+2) : ℕ) • x = 0)
    (h : Available S (fun t => width (G t)) c L)
    (p : J → Record → Prop) (hn : ∀ t X, attains X (G t) (c t) → p t X) :
    Holds S p := by
  obtain ⟨n,hcount⟩ := quotient_counts G c hc hk
  obtain ⟨h,hh,X,fx,B,M,fb,db,fm,nm,K,D,hk,hd,growth,pa,realize⟩ := h n
  refine height_transfer _ _ S.total pa ?_ S.positive K D hk hd growth
    (Fintype.card M * cost (WithFinal G c) h) ?_ ?_
  · filter_upwards [S.upper] with x hx
    exact (Nat.card_le_card_of_injective Subtype.val
      (Subtype.val_injective : Function.Injective (Subtype.val : {y // ∀ t, p t (S.A x y t)} → S.Y x))).trans hx
  · exact Nat.mul_pos Fintype.card_pos (by unfold cost; positivity)
  filter_upwards [realize] with x hx
  obtain ⟨tw,inj,model⟩ := hx
  refine (hcount h hh (X x) (S.Y (x*K)) B M tw (S.A _) inj model).trans (Nat.mul_le_mul_left _ ?_)
  apply Nat.card_le_card_of_injective (fun y => ⟨y.val,fun t => hn t _ (y.property t)⟩)
  exact fun _ _ he => Subtype.ext (congrArg (fun z : {y // ∀ t, p t (S.A (x*K) y t)} => z.val) he)

theorem joint_quotients (hc : ∀ t, c t ≤ 1) (hk : ∀ t, ∀ x : G t, (2^(L+2) : ℕ) • x = 0)
    (h : Available S (fun t => width (G t)) c L) :
    Holds S (fun t X => attains X (G t) (c t)) :=
  quotient_proportion G c S hc hk h _ (fun _ _ h => h)

end Nilsson.Hessian
