module

public import Nilsson.CochainSquare
import Mathlib.Tactic.Abel

/-!
Derive the two-edge and four-corner expansions of the eliminated lift
from the constant kernel coordinates and the invertible block at zero.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian.Column
open Obstruction

attribute [local instance] Column.xGroup Column.yGroup

variable {q : ℕ} {E U Z : Type*} [AddCommGroup E] [AddCommGroup U] [AddCommGroup Z]
  [Module F U] [Module F Z] {D : U →ₗ[F] Z} {test : Z →ₗ[F] F} {m : E → ℕ}
  (P : Column q E U Z D test m)

/-- The complementary coordinates of the lift vary. Projecting the
operator to the image block and applying the inverse block at the
origin gives R. The eliminated lift has zero image in this block. -/
structure Elimination where
  V : AddSubgroup P.X
  R : P.Y →+ P.X
  fixed : ∀ s, P.lift s - P.lift 0 ∈ V
  left : ∀ v ∈ V, R (P.op 0 v) = v
  eliminated : ∀ s, R (P.op s (P.lift s)) = 0

/-- Only the operator, before any elimination, is specified on the square. -/
def OpFace (g h : E) (L M N : U →ₗ[F] Z) : Prop :=
  ∃ (l k n : P.X →+ P.Y),
    (∀ x, P.modY (l x) = L (P.modX x)) ∧
    (∀ x, P.modY (k x) = M (P.modX x)) ∧
    (∀ x, P.modY (n x) = N (P.modX x)) ∧
    P.op g = P.op 0 + (2 : ℕ) • l ∧
    P.op h = P.op 0 + (2 : ℕ) • k ∧
    P.op (g+h) = P.op 0 + (2 : ℕ) • l + (2 : ℕ) • k + (4 : ℕ) • n

theorem correction (T : P.Elimination) (s : E) :
    P.lift s - P.lift 0 = T.R (P.op 0 (P.lift s)) := by
  have he := T.left _ (T.fixed s)
  rw [map_sub, map_sub, T.eliminated, sub_zero] at he
  exact he.symm

theorem edge_lift (T : P.Elimination) (g : E) (l : P.X →+ P.Y)
    (hg : P.op g = P.op 0 + (2 : ℕ) • l) :
    P.lift g = P.lift 0 + (2 : ℕ) • (-T.R (l (P.lift g))) := by
  have h := T.eliminated g
  rw [hg, AddMonoidHom.add_apply, nsmul_apply, map_add, map_nsmul,
    ← correction P T] at h
  rw [smul_neg, ← sub_eq_add_neg, eq_sub_iff_add_eq]
  rw [sub_add_eq_add_sub] at h
  exact sub_eq_zero.mp h

/-- No polynomial expansion of the lift is required. The mixed correction
is forced to be divisible by four by the block equations. -/
theorem lift_square (T : P.Elimination) (g h : E) (L M N : U →ₗ[F] Z)
    (hf : P.OpFace g h L M N) : P.Face g h L M N := by
  obtain ⟨l,k,n,hl,hk,hn,og,oh,ogh⟩ := hf
  let a := -T.R (l (P.lift g))
  let b := -T.R (k (P.lift h))
  have hg : P.lift g = P.lift 0 + (2 : ℕ) • a := edge_lift P T _ _ og
  have hh : P.lift h = P.lift 0 + (2 : ℕ) • b := edge_lift P T _ _ oh
  let d := -T.R (l (P.lift (g+h))) - T.R (k (P.lift (g+h))) -
    (2 : ℕ) • T.R (n (P.lift (g+h)))
  let c := T.R (l (a-d)) + T.R (k (b-d)) - T.R (n (P.lift (g+h)))
  refine ⟨l,k,n,a,b,c,hl,hk,hn,og,oh,ogh,hg,hh,?_⟩
  have e := T.eliminated (g+h)
  simp only [ogh, AddMonoidHom.add_apply, nsmul_apply, map_add, map_nsmul,
    ← correction P T] at e
  have hd : P.lift (g+h) = P.lift 0 + (2 : ℕ) • d := by
    apply sub_eq_zero.mp
    convert e using 1
    unfold d
    abel
  have ea : P.lift g - P.lift (g+h) = (2 : ℕ) • (a-d) := by rw [hg, hd]; abel
  have eb : P.lift h - P.lift (g+h) = (2 : ℕ) • (b-d) := by rw [hh, hd]; abel
  have el := congrArg (fun v => T.R (l v)) ea
  have ek := congrArg (fun v => T.R (k v)) eb
  simp only [map_sub, map_nsmul] at el ek
  have ec : d = a + b + (2 : ℕ) • c := by
    unfold c
    simp only [map_sub]
    rw [smul_sub, smul_add, ← el, ← ek]
    unfold d a b
    abel
  rw [hd, ec]
  abel

end Nilsson.Hessian.Column
