module

public import Nilsson.DiagonalSites
public import Nilsson.PlaneOutcome

/-!
The height implications for all finite abelian two-groups and
perfect pairing types, with no external tensor estimates.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian

open Filter Selmer Obstruction Weighted Digits

attribute [local instance] Model.ord Model.fin

variable {J : Type} [DecidableEq J] [Fintype J] [Nonempty J] {L : ℕ}

variable (G : J → Type) [∀ t, AddCommGroup (G t)] [∀ t, Finite (G t)]

theorem direct_group_transfer
    (killed : ∀ t, ∀ x : G t, (2^(L+2) : ℕ) • x = 0) : GroupTransfer G L := by
  choose P hP using fun t => plan_exists (G t) _ (killed t)
  let T (t : J) : Model (G t) (L+2) :=
    { I := Coords G t
      plan := P t
      target := (hP t).some }
  obtain ⟨n,hn⟩ := direct_height P
  refine ⟨n,?_⟩
  intro h hh X Y _ _ B M _ _ _ _ total K D hk hd pos ub growth pa A realize
  refine hn h hh X Y B M total K D hk hd pos ub growth pa
    (fun x y => ∀ t, (A x y t).goal (G t)) ?_
  filter_upwards [realize] with x hx
  obtain ⟨tw,inj,model⟩ := hx
  refine ⟨tw,inj,fun a => ?_⟩
  obtain ⟨F⟩ := model a
  exact ⟨ObservedPool.pool T F⟩

theorem direct_groups
    (primary : ∀ t, ∀ x : G t, ∃ d : ℕ, (2^d : ℕ) • x = 0) :
    ∃ L, GroupTransfer G L := by
  obtain ⟨L,hL⟩ := common_power G primary
  exact ⟨L,direct_group_transfer G hL⟩

end Nilsson.Hessian

namespace Nilsson.Symplectic
open Selmer Hessian Filter Digits Weighted Obstruction
open scoped Classical

variable {J : Type} [DecidableEq J] [Fintype J] [Nonempty J] {L : ℕ}
variable (H : J → Type) [∀ t, AddCommGroup (H t)] [∀ t, Finite (H t)]

theorem direct_exact_transfer
    (killed : ∀ t, ∀ v : H t, (2^(L+2) : ℕ) • v = 0)
    (perfect : ∀ t, Nonempty (Perfect (H t) QZ)) : ExactTransfer H L := by
  choose G ga fg hs using fun t =>
    (perfect t).some.isDouble (fun v => ⟨L+2,killed t v⟩)
  let e (t : J) := (hs t).some
  have he : (fun t => twoWidth (H t)) = (fun t => width (G t)) :=
    funext fun t => (exact_width (e t) (killed t)).symm
  obtain ⟨n,hn⟩ := direct_group_transfer G (fun t => IsDouble.killed (e t) (killed t))
  refine ⟨n,?_⟩
  intro h hh X Y _ _ B M _ _ _ _ total K D hk hd pos ub growth pa A realize
  let good (d : J → ℕ) := ∀ᶠ x in atTop, ∃ tw : X x → M → Bits B → Y (x*K),
      (∀ m c, Function.Injective fun a => tw a m c) ∧
      (∀ a, Nonempty (ObservedPool (fun t => Fin (d t)) L h B M
        (fun m c => A (x*K) (tw a m c))))
  change good (fun t => twoWidth (H t)) at realize
  rw [he] at realize
  have hu := hn h hh X Y B M total K D hk hd pos ub growth pa A realize
  have goal (x : ℝ) (y : Y x) : (∀ t, (A x y t).goal (G t)) =
      (∀ t, attained (A x y t) (H t)) :=
    congrArg (fun p : J → Prop => ∀ t, p t) (funext fun t => goal_eq (A x y t) (e t))
  simp_rw [goal] at hu
  exact hu

theorem direct_exact
    (primary : ∀ t, ∀ v : H t, ∃ d : ℕ, (2^d : ℕ) • v = 0)
    (perfect : ∀ t, Nonempty (Perfect (H t) QZ)) : ∃ L, ExactTransfer H L := by
  obtain ⟨L,hL⟩ := common_power H primary
  exact ⟨L,direct_exact_transfer H hL perfect⟩
end Nilsson.Symplectic

