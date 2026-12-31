module

public import Nilsson.MotiveComposite
public import Nilsson.MotiveObject
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Algebra.Hom.Rat

/-! Polynomial action on the direct sum of Chow groups below the cutoff.
The action is contravariant, so products are reversed. -/
@[expose] public section
noncomputable section
namespace Nilsson.Motive
open CategoryTheory Polynomial

variable {C : Type*} [Category C] [Preadditive C] [Linear ℚ C]
    (L : ℕ → C) (r : ℕ) {M : C}

/-- A finite product is also the direct sum, with no restriction at r = 0. -/
abbrev CH (M : C) := ∀ j : Fin r, M ⟶ L j

def chow (x : End M) : Module.End ℚ (CH L r M) where
  toFun c j := x.asHom ≫ c j
  map_add' c b := by funext j; exact Preadditive.comp_add M M (L j) x.asHom (c j) (b j)
  map_smul' t c := by funext j; exact Linear.comp_smul _ _ _ x.asHom t (c j)

theorem chow_apply (x : End M) (c : CH L r M) (j : Fin r) :
    chow L r x c j = x.asHom ≫ c j := rfl

theorem chow_zero (x : End M) : chow L r x = 0 ↔ Vanishes L r x.asHom := by
  constructor
  · intro h j hj b
    classical
    let i : Fin r := ⟨j,hj⟩
    let c : CH L r M := Pi.single i b
    have e := congrFun (DFunLike.congr_fun h c) i
    rw [chow_apply,show c i = b by unfold c; rw [Pi.single_eq_same]] at e
    exact e
  intro h
  apply LinearMap.ext
  intro c
  funext j
  exact h _ j.isLt _

theorem chow_add (x y : End M) : chow L r (x+y) = chow L r x + chow L r y := by
  apply LinearMap.ext
  intro c
  funext j
  exact Preadditive.add_comp M M (L j) x.asHom y.asHom (c j)

theorem chow_mul (x y : End M) : chow L r (x*y) = chow L r y * chow L r x := by
  apply LinearMap.ext
  intro c
  funext j
  exact Category.assoc y.asHom x.asHom (c j)

theorem chow_one : chow L r (1 : End M) = 1 := by
  apply LinearMap.ext
  intro c
  funext j
  exact Category.id_comp (c j)

theorem chow_scalar (a : ℚ) (x : End M) : chow L r (a • x) = a • chow L r x := by
  apply LinearMap.ext
  intro c
  funext j
  exact Linear.smul_comp _ _ _ a x.asHom (c j)

theorem chow_pow (x : End M) (n : ℕ) : chow L r (x^n) = (chow L r x)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,chow_one]
  | succ n ih => rw [pow_succ,chow_mul,ih,pow_succ']

theorem chow_polynomial (x : End M) (p : ℚ[X]) :
    chow L r (aeval x p) = aeval (chow L r x) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,chow_add,hp,hq]
  | monomial n a =>
    rw [aeval_monomial,aeval_monomial,Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,smul_mul_assoc,one_mul,
      chow_scalar,chow_pow]

end Nilsson.Motive
