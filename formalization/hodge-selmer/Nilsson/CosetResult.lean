module

public import Nilsson.CosetHeight

/-!
The positive-lower-proportion implication from arithmetic realization
and height-growth hypotheses for finite twist pools.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian

open Filter Selmer Obstruction Weighted Digits

variable {J : Type} [DecidableEq J] [Fintype J] [Nonempty J] {I : J → Type}
  [∀ t, LinearOrder (I t)] [∀ t, Fintype (I t)] {L : ℕ}

def HeightConclusion (P : ∀ t, Plan (I t) (L+2)) :=
  ∃ n : ℕ, ∀ h ≥ n, ∀ (X Y : ℝ → Type) [∀ x, Finite (X x)] [∀ x, Finite (Y x)]
    (B M : Type) [Fintype B] [DecidableEq B] [Fintype M] [Nonempty M]
    (total : ℝ → ℕ) (K D : ℝ), 0 < K → 0 < D →
    (∀ᶠ x in atTop, 0 < total x) →
    (∀ᶠ x in atTop, Nat.card (Y x) ≤ total x) →
    (∀ᶠ x in atTop, (total (x*K) : ℝ) ≤ D * total x) →
    0 < proportion (fun x => Nat.card (X x)) total →
    ∀ target : ∀ x, Y x → Prop,
    (∀ᶠ x in atTop, ∃ tw : X x → M → Bits B → Y (x*K),
      (∀ m c, Function.Injective fun a => tw a m c) ∧
      (∀ a, Nonempty (Pool P h B M (fun m c => target (x*K) (tw a m c))))) →
    0 < proportion (fun x => Nat.card {y // target x y}) total

omit [Nonempty J] in
theorem height_of_counts (P : ∀ t, Plan (I t) (L+2)) (h : Counts P) : HeightConclusion P := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n,?_⟩
  intro h hh X Y _ _ B M _ _ _ _ total K D hk hd pos ub growth pa target realize
  refine height_transfer _ _ total pa ?_ pos K D hk hd growth
    (Fintype.card M * cost I h) ?_ ?_
  · filter_upwards [ub] with x hx
    exact (Nat.card_le_card_of_injective Subtype.val
      (Subtype.val_injective : Function.Injective (Subtype.val : {y // target x y} → Y x))).trans hx
  · exact Nat.mul_pos Fintype.card_pos (by unfold cost; positivity)
  filter_upwards [realize] with x hx
  obtain ⟨tw,inj,model⟩ := hx
  exact hn h hh (X x) (Y (x*K)) B M tw (target _) inj model

theorem joint_height (inverse : 0 < L → TensorInverse) (P : ∀ t, Plan (I t) (L+2)) :
    HeightConclusion P := height_of_counts P (joint_counts inverse P)

theorem four_height (P : ∀ t, Plan (I t) (0+2)) :
    HeightConclusion P := height_of_counts P (four_counts P)

end Nilsson.Hessian
