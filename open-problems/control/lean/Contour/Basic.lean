import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word balls and colorings

We use a left-invariant word metric. A ball is represented by words with
identity padding, so its natural radius is an upper bound on word length.
-/

noncomputable section
open Classical
open scoped Pointwise

namespace Contour
variable {G : Type*} [Group G] (T W : G)

/-- A finite symmetric alphabet for two generators with identity padding. -/
def alphabet : Finset G := {1, T, T⁻¹, W, W⁻¹}

/-- Closed ball about the identity for the two indicated generators. -/
def ball (r : ℕ) : Finset G := (alphabet T W)^r

/-- Monochromatic chain with steps of length at most r. -/
def Chain {C : Type*} (r : ℕ) (c : G → C) : G → G → Prop :=
  Relation.ReflTransGen (fun x y ↦ c x = c y ∧ x⁻¹ * y ∈ ball T W r)

/-- A coloring by q colors with all r-components of diameter ≤ D. -/
def Colors (q r D : ℕ) : Prop :=
  ∃ c : G → Fin q, ∀ x y, Chain T W r c x y → x⁻¹ * y ∈ ball T W D

@[simp] theorem ball_zero : ball T W 0 = 1 := pow_zero _

@[simp] theorem ball_one : ball T W 1 = alphabet T W := pow_one _

theorem ball_add (n m : ℕ) : ball T W (n+m) = ball T W n * ball T W m :=
  pow_add _ _ _

@[simp] theorem mem_alphabet {x : G} :
    x ∈ alphabet T W ↔ x = 1 ∨ x = T ∨ x = T⁻¹ ∨ x = W ∨ x = W⁻¹ := by
  simp [alphabet]

theorem card_ball (r : ℕ) : (ball T W r).card ≤ 5^r := by
  have ha : (alphabet T W).card ≤ 5 := by
    unfold alphabet
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    simp
  induction r with
  | zero => simp
  | succ r ih =>
    rw [ball_add, ball_one, pow_succ]
    exact Finset.card_mul_le.trans (Nat.mul_le_mul ih ha)

variable {T W} {x y : G} {r s : ℕ}

theorem mem_product (hx : x ∈ ball T W r) (hy : y ∈ ball T W s) :
    x * y ∈ ball T W (r+s) := by
  rw [ball_add]
  exact Finset.mem_mul.mpr ⟨x,hx,y,hy,rfl⟩

@[simp] theorem one_mem (T W : G) (r : ℕ) : (1 : G) ∈ ball T W r := by
  induction r with
  | zero => simp
  | succ r ih =>
    simpa only [one_mul] using mem_product ih (show (1 : G) ∈ ball T W 1 by simp)

theorem enlarge (hrs : r ≤ s) (hx : x ∈ ball T W r) : x ∈ ball T W s := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hrs
  simpa only [mul_one] using mem_product hx (one_mem T W a)

theorem mem_inverse (hx : x ∈ ball T W r) : x⁻¹ ∈ ball T W r := by
  induction r generalizing x with
  | zero => simpa using hx
  | succ r ih =>
    rw [ball_add, ball_one] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hx
    have hbi : b⁻¹ ∈ ball T W 1 := by
      rcases (mem_alphabet _ _).mp hb with rfl|rfl|rfl|rfl|rfl <;> simp
    rw [mul_inv_rev, add_comm r]
    exact mem_product hbi (ih ha)

theorem mem_distance_symm (h : x⁻¹ * y ∈ ball T W r) : y⁻¹ * x ∈ ball T W r := by
  simpa using mem_inverse h

theorem mem_natpow (h : x ∈ ball T W 1) (r : ℕ) : x^r ∈ ball T W r := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ]; exact mem_product ih h

theorem mem_intpow (h : x ∈ ball T W 1) (i : ℤ) : x^i ∈ ball T W i.natAbs := by
  cases i with
  | ofNat n => simpa using mem_natpow h n
  | negSucc n => simpa using mem_inverse (mem_natpow h (n+1))

theorem mem_shift (T W : G) (i : ℤ) : T^i ∈ ball T W i.natAbs :=
  mem_intpow (by simp) i

theorem mem_switch (T W : G) (r : ℕ) : W^r ∈ ball T W r :=
  mem_natpow (by simp) r

theorem generated_bound (hgen : Subgroup.closure ({T,W} : Set G) = ⊤) (x : G) :
    ∃ r, x ∈ ball T W r := by
  have hx : x ∈ Subgroup.closure ({T,W} : Set G) := hgen ▸ Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    simp at hx
    rcases hx with rfl|rfl <;> exact ⟨1,by simp⟩
  | one => exact ⟨0,one_mem ..⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨_,mem_product hu hv⟩
  | inv x _ hx =>
    obtain ⟨u, hu⟩ := hx
    exact ⟨_,mem_inverse hu⟩

theorem finite_bound (hgen : Subgroup.closure ({T,W} : Set G) = ⊤)
    {A : Set G} (hA : A.Finite) : ∃ r, ∀ x ∈ A, x ∈ ball T W r := by
  choose b hb using generated_bound hgen
  exact ⟨hA.toFinset.sup b,fun x hx ↦ enlarge
    (Finset.le_sup (f := b) (hA.mem_toFinset.mpr hx)) (hb x)⟩

variable {C : Type*} {c : G → C}

theorem Chain.same (p : Chain T W r c x y) : c x = c y := by
  induction p with
  | refl => rfl
  | tail _ h ih => exact ih.trans h.1

theorem Chain.step (hc : c x = c y) (hd : x⁻¹ * y ∈ ball T W r) :
    Chain T W r c x y := Relation.ReflTransGen.single ⟨hc,hd⟩

theorem Chain.symm (p : Chain T W r c x y) : Chain T W r c y x :=
  Relation.ReflTransGen.symmetric (fun _ _ h ↦ ⟨h.1.symm, mem_distance_symm h.2⟩) p

theorem Chain.trans {z : G} (p : Chain T W r c x y) (q : Chain T W r c y z) :
    Chain T W r c x z := Relation.ReflTransGen.trans p q

theorem Colors.weaken {q D : ℕ} (h : Colors T W q s D) (hrs : r ≤ s) :
    Colors T W q r D := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,fun x y p ↦ hc x y ?_⟩
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact .tail ih ⟨h.1, enlarge hrs h.2⟩

end Contour
