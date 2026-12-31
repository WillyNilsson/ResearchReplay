module

public import Nilsson.FourMainVolume

/-! # The chain of exterior multiplications -/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain.Column

open Finset Module
open scoped Classical

variable {G K I : Type*} [Group G] [Field K]
  {C : CM G K I} {X Y Z : Column G K}

theorem scalar_unique {g : G} {z w : Kˣ} (hz : X.Scalar g z) (hw : X.Scalar g w) :
    z = w := by
  obtain ⟨x,hx⟩ := exists_ne (0 : X.V)
  exact Units.ext ((smul_left_injective K hx) ((hz x).symm.trans (hw x)))

/-- Each basis wedge in a weight-one module with a dominant sign
and at most one exceptional direction has weight ±1 after subtracting
(j−1) times that sign. This includes the top exterior line. -/
theorem wedge_weight {ι : Type*} (e : Bool) (slot : ι → Bool)
    (exceptional : ∀ a b, slot a ≠ e → slot b ≠ e → a = b)
    (s : Finset ι) :
    let b := ∑ x ∈ s, sign (slot x) - ((s.card:ℤ)-1)*sign e
    b = 1 ∨ b = -1 := by
  let t := s.filter (fun x => slot x ≠ e)
  have hc : t.card ≤ 1 := card_le_one.mpr (fun x hx y hy =>
    exceptional x y (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  have he (x : ι) : sign (slot x) =
      sign e - (if slot x ≠ e then 2 * sign e else 0) := by
    cases e <;> cases slot x <;> simp [sign]
  have hw : ∑ x ∈ s, sign (slot x) =
      (s.card:ℤ) * sign e - (t.card:ℤ) * (2 * sign e) := by
    simp_rw [he,sum_sub_distrib,← sum_filter]
    simp [t]
  dsimp only
  rw [hw]
  cases e <;> simp only [sign, Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- At step j→j+1 the common shift formula cancels to a single
sign, so one CM slot suffices. -/
def wedgeStep (j : ℕ) (e : I → Bool) (f : X.V →ₗ[K] Y.V →ₗ[K] Z.V)
    (span : Submodule.span K (Set.range fun v : X.V × Y.V => f v.1 v.2) = ⊤)
    (test : C.Test 1 (fun i => -(j:ℤ) * sign (e i) - (-((j:ℤ)-1) * sign (e i)))
      fun g z => ∀ x y, (z:K) • Z.act g (f x y) = f (X.act g x) (Y.act g y)) :
    Step C X Y Z where
  f := f
  span := span
  b i := -(j:ℤ) * sign (e i) - (-((j:ℤ)-1) * sign (e i))
  test := test
  unit i := by cases e i <;> simp [sign]; omega

universe u

/-- Positions 1 through d are used. The column at d is a CM line.
A spanning multiplication is enough at each step. -/
structure Wedge (C : CM G K I) (X : Column.{_,_,u} G K) where
  R : ℕ → Column.{_,_,u} G K
  first : Version C X (R 1)
  last : Companion C (R (finrank K X.V))
  mul : ∀ j, 1 ≤ j → j < finrank K X.V → Step C (R j) X (R (j+1))

theorem Wedge.scalar (p : Wedge C X) {g : G} {z : Kˣ} (hg : C.trivial g)
    (hz : X.Scalar g z) (j : ℕ) (hj : 1 ≤ j) (hd : j ≤ finrank K X.V) :
    (p.R j).Scalar g (z^j) := by
  induction j, hj using Nat.le_induction with
  | base => rw [pow_one]; exact p.first.scalar hg hz
  | succ j hj ih =>
    rw [pow_succ]
    exact (p.mul j hj hd).scalar hg (ih (Nat.le_of_succ_le hd)) hz

/-- Lemma wedge on the scalar remaining after inner adjustment. -/
theorem Wedge.root (p : Wedge C X) {g : G} {z : Kˣ} (hg : C.trivial g)
    (hz : X.Scalar g z) : z ^ finrank K X.V = 1 := by
  apply scalar_unique (p.scalar hg hz _ (finrank_pos (R := K) (M := X.V)) le_rfl)
  rw [scalar_fix]
  exact fun v => LinearMap.congr_fun (p.last.fixed hg) v

theorem Wedge.det (p : Wedge C X) {g : G} {z : Kˣ} (hg : C.trivial g)
    (hz : X.Scalar g z) : LinearEquiv.det (X.act g) = 1 := by
  rw [scalar_det hz,p.root hg hz]

end Nilsson.FourMain.Column

#print axioms Nilsson.FourMain.Column.wedge_weight
#print axioms Nilsson.FourMain.Column.Wedge.scalar
#print axioms Nilsson.FourMain.Column.Wedge.root
#print axioms Nilsson.FourMain.Column.Wedge.det
