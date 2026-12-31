module

public import Nilsson.RelativeSites

/-!
The old cochain source at a single twist. A control determines a
paired group, and actual lifts at four are represented by cochains.
Solvability of a linearized cochain equation is not among the inputs.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian

open Selmer Obstruction Module
open scoped Classical

structure OldPair (V : Type) [AddCommGroup V] [Module F V] where
  G : Type
  Q : Type
  C : Type
  [gg : AddCommGroup G]
  [qq : AddCommGroup Q]
  [cc : AddCommGroup C]
  [div : DivisibleBy C ℤ]
  base : V →+ G
  spans : ∀ g, (2:ℕ) • g = 0 → ∃ x, base x = g
  pair : G →+ G →+ C
  duality : PerfectMod pair Q
  bit : F →+ C
  faithful : Function.Injective bit
  matrix : AltSpace V
  represents : ∀ x y, pair (base x) (base y) = bit (matrix.val y x)

attribute [local instance] OldPair.gg OldPair.qq OldPair.cc OldPair.div Rows.finite

theorem OldPair.half {V : Type} [AddCommGroup V] [Module F V] (P : OldPair V)
    (x : V) (hx : ∀ y, P.matrix.val y x = 0) : ∃ z, (2:ℕ) • z = P.base x := by
  apply P.duality.orthogonal
  intro g hg
  obtain ⟨y,rfl⟩ := P.spans g hg
  rw [P.represents,hx,map_zero]

structure PreCut (C V : Type) [AddCommGroup C] [Module F C]
    [AddCommGroup V] [Module F V] where
  U : Type
  Z : Type
  X : Type
  Y : Type
  [gu : AddCommGroup U]
  [gz : AddCommGroup Z]
  [gx : AddCommGroup X]
  [gy : AddCommGroup Y]
  [mu : Module F U]
  [mz : Module F Z]
  rows : Rows C U Z
  D : U →ₗ[F] Z
  w : V →ₗ[F] U
  test : V →ₗ[F] Z →ₗ[F] F
  kernel : ∀ x, D (w x) = 0
  exact : ∀ u, D u = 0 → ∃ x, w x = u
  modX : X →+ U
  modY : Y →+ Z
  even : ∀ u, modX u = 0 → ∃ v, u = (2:ℕ) • v
  cancel : ∀ u v, (4:ℕ) • u = (4:ℕ) • v → modY u = modY v
  op : C → X →+ Y
  H : rows.J → X →+ Y
  signed : ∀ A, op A = op 0 + (2:ℕ) • ∑ j, (rows.χ j A).val • H j
  reduction : ∀ u, modY (op 0 u) = D (modX u)
  coefficient : ∀ j u, modY (H j u) = rows.H j (modX u)
  family : C → OldPair V
  seed : ∀ x, ∃ (u : X) (r : Y), modX u = w x ∧ op 0 u = (2:ℕ) • r
  realizes : ∀ A x, ∀ z : (family A).G, (2:ℕ) • z = (family A).base x →
    ∃ (u : X) (r : Y), modX u = w x ∧ op A u = (4:ℕ) • r
  evaluation : ∀ A x u r, modX u = w x → op A u = (2:ℕ) • r → ∀ y,
    (family A).pair ((family A).base x) ((family A).base y) =
      (family A).bit (test y (modY r))

end Nilsson.Hessian
