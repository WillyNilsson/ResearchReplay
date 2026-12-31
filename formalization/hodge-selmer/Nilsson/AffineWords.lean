module

public import Mathlib.LinearAlgebra.ExteriorPower.Pairing
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
Coordinate words in the rational affine exterior power of the family
Pₘ. The indices on f, h, u in Lean run from 0 to m-1. Letter.o denotes
the separate constant parameter u₀ of the manuscript.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine
open Module exteriorPower

inductive Letter (m : ℕ) where
  | o
  | f (j : Fin m)
  | h (j : Fin m)
  | u (j : Fin m)
  deriving DecidableEq

open Letter

abbrev V (m : ℕ) := Letter m → ℚ
abbrev D (m : ℕ) := ⋀[ℚ]^(m+2) (V m)
abbrev Word (m : ℕ) := Fin (m+2) → Letter m

variable {m : ℕ}

def e (a : Letter m) : V m := Pi.single a 1
def φ (a : Letter m) : Dual ℚ (V m) := LinearMap.proj a

@[simp] theorem eval (a b : Letter m) : φ a (e b) = if a = b then 1 else 0 := by
  simp [φ,e,Pi.single_apply]

def word {A : Type*} (x y : A) (p : Fin m → A) : Fin (m+2) → A :=
  Matrix.vecCons x (Matrix.vecCons y p)

def slot (i : Fin m) : Fin (m+2) := i.succ.succ

@[simp] theorem word_zero {A : Type*} (x y : A) (p : Fin m → A) :
    word x y p 0 = x := rfl
@[simp] theorem word_one {A : Type*} (x y : A) (p : Fin m → A) :
    word x y p (Fin.succ 0) = y := rfl
@[simp] theorem word_slot {A : Type*} (x y : A) (p : Fin m → A) (i : Fin m) :
    word x y p (slot i) = p i := rfl

theorem word_ext {A : Type*} {w v : Fin (m+2) → A}
    (ho : w 0 = v 0) (hf : w (Fin.succ 0) = v (Fin.succ 0))
    (h : ∀ i, w (slot i) = v (slot i)) : w = v := by
  funext k
  refine Fin.cases ho (fun j => ?_) k
  exact Fin.cases hf h j

def term (w : Word m) : D m := ιMulti ℚ (m+2) (e ∘ w)

def coeff (w : Word m) : Dual ℚ (D m) :=
  alternatingMapToDual ℚ (V m) (m+2) (φ ∘ w)

theorem coeff_term (w v : Word m) :
    coeff w (term v) = Matrix.det (Matrix.of fun i j => if w j = v i then (1:ℚ) else 0) := by
  simp only [coeff, term, alternatingMapToDual_apply_ιMulti, Function.comp_apply, eval]

theorem coeff_self {w : Word m} (hw : Function.Injective w) : coeff w (term w) = 1 := by
  rw [coeff_term, ← Matrix.det_one (n := Fin (m+2))]
  congr 1
  ext i j
  simp [Matrix.one_apply, hw.eq_iff, eq_comm]

def tangent : Letter m → ℕ
  | .f _ | .h _ => 1
  | _ => 0

def count (w : Word m) : ℕ := ∑ i, tangent (w i)

theorem count_word (x y : Letter m) (p : Fin m → Letter m) :
    count (word x y p) = tangent x + (tangent y + ∑ i, tangent (p i)) := by
  unfold count
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  rfl

/-- Fʳ is spanned by basis monomials with at least r+1 tangent slots. -/
def filtration (m r : ℕ) : Submodule ℚ (D m) :=
  Submodule.span ℚ {x | ∃ w, count w > r ∧ term w = x}

theorem term_mem {w : Word m} {r : ℕ} (h : r < count w) : term w ∈ filtration m r :=
  Submodule.subset_span ⟨w,h,rfl⟩

theorem filtration_antitone {r s : ℕ} (h : r ≤ s) : filtration m s ≤ filtration m r := by
  apply Submodule.span_mono
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, lt_of_le_of_lt h hw, rfl⟩

/-- Any nonzero determinant coefficient forces equality of the two
coordinate words after some permutation of their slots. -/
theorem permutation {w v : Word m} (h : coeff w (term v) ≠ 0) :
    ∃ σ : Equiv.Perm (Fin (m+2)), ∀ i, w i = v (σ i) := by
  rw [coeff_term, Matrix.det_apply] at h
  by_contra! hbad
  apply h
  refine Finset.sum_eq_zero fun σ _ => ?_
  obtain ⟨i,hi⟩ := hbad σ
  have hz : (∏ j, (Matrix.of fun a b => if w b = v a then (1:ℚ) else 0) (σ j) j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  rw [hz, smul_zero]

theorem detect {w : Word m} {r : ℕ} (hw : count w ≤ r) {x : D m}
    (hx : x ∈ filtration m r) : coeff w x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v,hv,rfl⟩ := hx
    by_contra hn
    obtain ⟨σ,hσ⟩ := permutation hn
    have e : count w = count v := by
      unfold count
      simp only [hσ]
      exact Equiv.sum_comp σ (fun i => tangent (v i))
    omega
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [map_smul, hx, smul_zero]

theorem natural (g : V m →ₗ[ℚ] V m) (w : Word m) (x : D m) :
    coeff w (exteriorPower.map (m+2) g x) =
      alternatingMapToDual ℚ (V m) (m+2) (fun i => (φ (w i)).comp g) x := by
  have hx : x ∈ Submodule.span ℚ (Set.range (ιMulti ℚ (m+2) (M := V m))) := by
    rw [ιMulti_span]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v,rfl⟩ := hx
    simp only [coeff, map_apply_ιMulti, alternatingMapToDual_apply_ιMulti,
      Function.comp_apply, LinearMap.comp_apply]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul a x _ hx => rw [map_smul, map_smul, map_smul, hx]

section Alternate
variable {X Y : Type*} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  (b : AlternatingMap ℚ X Y (Fin (m+2)))

/-- Expand in one slot when all other slots agree. -/
theorem one_change (p : Fin (m+2)) (v w z : Fin (m+2) → X)
    (hp : v p = w p + z p) (h : ∀ i, i ≠ p → v i = w i ∧ w i = z i) :
    b v = b w + b z := by
  have hw : w = Function.update v p (w p) := by
    funext i
    by_cases hi : i = p
    · subst i; simp
    rw [Function.update_of_ne hi]
    exact (h i hi).1.symm
  have hz : z = Function.update v p (z p) := by
    funext i
    by_cases hi : i = p
    · subst i; simp
    rw [Function.update_of_ne hi]
    exact ((h i hi).1.trans (h i hi).2).symm
  rw [hw, hz, ← b.map_update_add, ← hp, Function.update_eq_self]

/-- Adding the first slot to any subset of the other slots does not
change an alternating evaluation. This removes translation terms when
testing a coefficient containing the constant parameter. -/
theorem ignore_first (v w : Fin (m+2) → X) (h0 : v 0 = w 0)
    (h : ∀ i, v i = w i ∨ v i = w i + w 0) : b v = b w := by
  have aux (s : Finset (Fin (m+2))) (v : Fin (m+2) → X)
      (hv : v 0 = w 0) (he : ∀ i, v i = w i ∨ v i = w i + w 0)
      (hout : ∀ i ∉ s, v i = w i) : b v = b w := by
    induction s using Finset.induction_on generalizing v with
    | empty => rw [show v = w from funext fun i => hout i (by simp)]
    | insert i s hi ih =>
      let u := Function.update v i (w i)
      have hu0 : u 0 = w 0 := by
        by_cases e : i = 0
        · subst i; simp [u]
        simpa [u, Ne.symm e] using hv
      have hu : b u = b w := by
        apply ih u hu0
        · intro j
          by_cases e : j = i
          · subst j; simp [u]
          simpa [u,e] using he j
        intro j hj
        by_cases e : j = i
        · subst j; simp [u]
        simpa [u,e] using hout j (by simp [e,hj])
      by_cases eq : v i = w i
      · simpa only [u, ← eq, Function.update_eq_self] using hu
      have hi0 : i ≠ 0 := by rintro rfl; exact eq hv
      have e := (he i).resolve_left eq
      rw [← hu]
      conv_lhs => rw [← Function.update_eq_self i v, e]
      rw [b.map_update_add, ← hv, b.map_update_self _ hi0, add_zero]
  exact aux Finset.univ v h0 h (by simp)

end Alternate
end Nilsson.Affine
