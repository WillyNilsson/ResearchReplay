module

public import Nilsson.SimultaneousCuts

/-!
When the original two-Selmer dimension is at least two, the full
first-variation identity already separates every nonzero vector.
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

variable {J : Type} [DecidableEq J] {W : J → Type}
  [∀ t, AddCommGroup (W t)] [∀ t, Module F (W t)] [∀ t, Fintype (W t)]
  {Q : ∀ t, Source (Controls W) (W t)}

theorem First.injective (h : First Q) (t : J) (ht : 2 ≤ finrank F (W t)) :
    Function.Injective (Q t).frame.w := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  let b := Module.finBasis F (W t)
  let _ : Nontrivial (Fin (finrank F (W t))) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; exact ht)
  apply b.repr.injective
  ext i
  obtain ⟨j,hj⟩ := exists_ne i
  let A := insertForm W t (rankOne (b.coord j) (b.coord i))
  have he := h t A (b j) x
  have hw : (Q t).w x = 0 := hx
  have hh : (A t).val (b j) x = 0 := he.symm.trans (by rw [hw,map_zero,map_zero])
  rw [show A = _ from rfl,insertForm_apply] at hh
  change b.coord j (b j) * b.coord i x + b.coord j x * b.coord i (b j) = 0 at hh
  simpa [Basis.coord_apply,Finsupp.single_apply,hj,hj.symm] using hh

end Nilsson.Hessian
