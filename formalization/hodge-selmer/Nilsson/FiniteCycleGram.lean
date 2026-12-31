module

public import Nilsson.FiniteCycleExterior

/-! # The induced invariant pairing on two alternating factors -/

@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle.Exterior

open Module Matrix
open scoped Classical

variable {K E I J Q : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup Q] [Module K Q] [Fintype J] [DecidableEq J]

variable (B : Form K E)

def columns (x : J → E) (q : Q) : E [⋀^J]→ₗ[K] Q :=
  (detRowAlternating.compLinearMap (LinearMap.pi (fun i => B (x i)))).smulRight q

def rows (y : J → E) (q : Q) : E [⋀^J]→ₗ[K] Q :=
  (detRowAlternating.compLinearMap (LinearMap.pi (fun i => B.flip (y i)))).smulRight q

theorem columns_rows (x y : J → E) (q : Q) : columns B x q y = rows B y q x :=
  congrArg (· • q) (det_transpose (Matrix.of fun i j => B (x i) (y j)))

def gram (J : Type*) [Fintype J] [DecidableEq J] (q : Q) :
    E [⋀^J]→ₗ[K] (E [⋀^J]→ₗ[K] Q) where
  toFun x := columns B x q
  map_update_add' x i a b := by
    apply AlternatingMap.ext
    intro y
    simp only [add_apply,columns_rows,AlternatingMap.map_update_add]
  map_update_smul' x i c a := by
    apply AlternatingMap.ext
    intro y
    simp only [smul_apply,columns_rows,AlternatingMap.map_update_smul,RingHom.id_apply]
  map_eq_zero_of_eq' x i j h hij := by
    apply AlternatingMap.ext
    intro y
    rw [columns_rows,AlternatingMap.map_eq_zero_of_eq _ _ h hij]
    rfl

theorem gram_eval (x y : J → E) (q : Q) :
    gram B J q x y = (Matrix.of fun i j => B (x i) (y j)).det • q :=
  columns_rows B x y q

theorem gram_invariant (J : Type*) [Fintype J] [DecidableEq J] (q : Q) :
    gram B J q ∈ two B Q J J := by
  intro g hg x y
  simp only [gram_eval,Function.comp_apply,hg _ _]

theorem gram_basis (u : Basis I K E) (hb : ∀ i j, B (u i) (u j) = if i = j then 1 else 0)
    (x : J → I) (hx : Function.Injective x) (q : Q) :
    gram B J q (u ∘ x) (u ∘ x) = q := by
  have he : Matrix.of (fun i j => B (u (x i)) (u (x j))) = (1 : Matrix J J K) := by
    ext i j
    simp only [Matrix.of_apply,hb,hx.eq_iff,Matrix.one_apply]
  rw [gram_eval]
  simp only [Function.comp_apply,he,det_one,one_smul]

end Nilsson.FiniteCycle.Exterior

#print axioms Nilsson.FiniteCycle.Exterior.gram_invariant
#print axioms Nilsson.FiniteCycle.Exterior.gram_basis
