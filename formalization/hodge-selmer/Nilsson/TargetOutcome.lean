module

public import Nilsson.TargetPool
public import Nilsson.TargetSize

/-!
The lower-proportion implication with arbitrary finite abelian
two-groups as inputs and the actual observed groups in its conclusion.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian

open Filter Selmer Obstruction Weighted Digits

attribute [local instance] Model.ord Model.fin

variable {J : Type} [DecidableEq J] [Fintype J] [Nonempty J] {L : ℕ}

abbrev Coords (G : J → Type) [∀ t, AddCommGroup (G t)] := fun t => Fin (width (G t))

def GroupTransfer (G : J → Type) [∀ t, AddCommGroup (G t)] (L : ℕ) :=
  ∃ n : ℕ, ∀ h ≥ n, ∀ (X Y : ℝ → Type) [∀ x, Finite (X x)] [∀ x, Finite (Y x)]
    (B M : Type) [Fintype B] [DecidableEq B] [Fintype M] [Nonempty M]
    (total : ℝ → ℕ) (K D : ℝ), 0 < K → 0 < D →
    (∀ᶠ x in atTop, 0 < total x) →
    (∀ᶠ x in atTop, Nat.card (Y x) ≤ total x) →
    (∀ᶠ x in atTop, (total (x*K) : ℝ) ≤ D * total x) →
    0 < proportion (fun x => Nat.card (X x)) total →
    ∀ A : ∀ x, Y x → J → Observation,
    (∀ᶠ x in atTop, ∃ tw : X x → M → Bits B → Y (x*K),
      (∀ m c, Function.Injective fun a => tw a m c) ∧
      (∀ a, Nonempty (ObservedPool (Coords G) L h B M
        (fun m c => A (x*K) (tw a m c))))) →
    0 < proportion (fun x => Nat.card {y // ∀ t, (A x y t).goal (G t)}) total

variable (G : J → Type) [∀ t, AddCommGroup (G t)] [∀ t, Finite (G t)]

theorem group_transfer (inverse : 0 < L → TensorInverse)
    (killed : ∀ t, ∀ x : G t, (2^(L+2) : ℕ) • x = 0) : GroupTransfer G L := by
  choose P hP using fun t => plan_exists (G t) _ (killed t)
  let T (t : J) : Model (G t) (L+2) :=
    { I := Coords G t
      plan := P t
      target := (hP t).some }
  obtain ⟨n,hn⟩ := joint_height inverse P
  refine ⟨n,?_⟩
  intro h hh X Y _ _ B M _ _ _ _ total K D hk hd pos ub growth pa A realize
  refine hn h hh X Y B M total K D hk hd pos ub growth pa
    (fun x y => ∀ t, (A x y t).goal (G t)) ?_
  filter_upwards [realize] with x hx
  obtain ⟨tw,inj,model⟩ := hx
  refine ⟨tw,inj,fun a => ?_⟩
  obtain ⟨F⟩ := model a
  exact ⟨ObservedPool.pool T F⟩

theorem four_groups (killed : ∀ t, ∀ x : G t, (4 : ℕ) • x = 0) : GroupTransfer G 0 :=
  group_transfer G (fun h => False.elim ((lt_irrefl 0) h)) killed

theorem all_groups (inverse : TensorInverse)
    (primary : ∀ t, ∀ x : G t, ∃ d : ℕ, (2^d : ℕ) • x = 0) :
    ∃ L, GroupTransfer G L := by
  obtain ⟨L,hL⟩ := common_power G primary
  exact ⟨L,group_transfer G (fun _ => inverse) hL⟩

end Nilsson.Hessian
