module

public import Nilsson.AffineShears
public import Mathlib.Order.Interval.Finset.Fin

/-!
The obstruction strings of th:arblate and th:latefull. The monomial
ordering keeps the slot of each missing parameter, so adjacent terms
of a boundary equation have the same sign.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine
open Module exteriorPower Letter

variable {m : ℕ}

def prev (t : Fin m) : Fin m := ⟨t.val-1, by omega⟩

def row (i j t : Fin m) : Letter m :=
  if i < t ∧ t ≤ j then f (prev t) else u t

def rung (i j k : Fin m) : Word m := word o (f k) (row i j)

def target (i j k : Fin m) : Word m :=
  word o (f k) (fun t => if t = i then h i else row i j t)

def topWord (k : Fin m) : Word m := word o (f k) u

/-- The horizontal period coefficient of the first quotient. -/
def J (A : Chain m) (j k : Fin m) : ℚ := coeff (topWord k) (A.1 j)

def z (A : Chain m) (i j k : Fin m) := coeff (rung i j k) (A.1 i)

def bottom (j k : Fin m) := if k < j then k.val + 1 else 0
def depth (j k : Fin m) := j.val + 1 - bottom j k

theorem bottom_le (j k : Fin m) : bottom j k ≤ j.val := by
  unfold bottom
  split <;> omega

theorem rung_top (j k : Fin m) : rung j j k = topWord k := by
  unfold rung topWord
  congr 1
  funext t
  exact ite_eq_right (by omega)

theorem weight_rung (i j k : Fin m) : count (rung i j k) = 1 + (j.val-i.val) := by
  rw [rung,count_word]
  have ht (t : Fin m) : tangent (row i j t) = if t ∈ Finset.Ioc i j then 1 else 0 := by
    simp only [row,Finset.mem_Ioc]
    split <;> rfl
  simp only [ht]
  simp [tangent]
  rw [← Fin.card_Ioc i j]
  congr 1
  ext; simp

theorem weight_target (i j k : Fin m) (hij : i ≤ j) :
    count (target i j k) = 1 + (j.val+1-i.val) := by
  rw [target,count_word]
  have ht (t : Fin m) :
      tangent (if t = i then h i else row i j t) =
        if t ∈ Finset.Icc i j then 1 else 0 := by
    simp only [row,Finset.mem_Icc]
    split_ifs <;> first | rfl | omega
  simp only [ht]
  simp [tangent]
  rw [← Fin.card_Icc i j]
  congr 1
  ext; simp

theorem slot_ne_zero (i : Fin m) : slot i ≠ 0 := Fin.succ_ne_zero _
theorem slot_ne_one (i : Fin m) : slot i ≠ Fin.succ 0 := fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h)
theorem slot_inj {i j : Fin m} : slot i = slot j ↔ i = j := by simp [slot]

theorem lone (i j k : Fin m) (t : Fin (m+2)) :
    t ≠ slot i → ∀ l, target i j k t ≠ h l := by
  refine Fin.cases (by simp [target]) (fun a => ?_) t
  refine Fin.cases (by intro _ l; change f k ≠ h l; simp) (fun b => ?_) a
  change slot b ≠ slot i → ∀ l, target i j k (slot b) ≠ h l
  simp only [target, word_slot, ne_eq, slot_inj]
  intro hb l
  simp only [ite_eq_right hb,row]
  split <;> simp

theorem replace_current (i j k : Fin m) :
    Function.update (target i j k) (slot i) (u i) = rung i j k := by
  apply word_ext
  · rw [Function.update_of_ne (slot_ne_zero i).symm]; rfl
  · rw [Function.update_of_ne (slot_ne_one i).symm]; rfl
  intro t
  by_cases ht : t = i
  · subst t; simp [rung,row]
  rw [Function.update_of_ne (mt slot_inj.mp ht)]
  simp [target, rung, ht]

theorem replace_prev (a i j k : Fin m) (hai : a.val+1 = i.val) (hij : i ≤ j) :
    Function.update (target i j k) (slot i) (f a) = rung a j k := by
  apply word_ext
  · rw [Function.update_of_ne (slot_ne_zero i).symm]; rfl
  · rw [Function.update_of_ne (slot_ne_one i).symm]; rfl
  intro t
  by_cases ht : t = i
  · subst t
    simp [rung,row, show a < i by omega, hij, show prev i = a by unfold prev; ext; simp; omega]
  rw [Function.update_of_ne (mt slot_inj.mp ht)]
  simp only [target, rung, word_slot, ite_eq_right ht, row]
  simp only [show i < t ↔ a < t by omega]

/-- These are equations on the full exterior chain, without a
restriction on its possible lower-filtration coefficients. -/
theorem recurrence (A : Chain m) (i j k : Fin m) (hij : i ≤ j) :
    coeff (target i j k) (boundary A) =
      z A i j k + ∑ a : Fin m, if a.val+1 = i.val then z A a j k else 0 := by
  have he (a : Fin m) :
      coeff (target i j k) (dg a (A.1 a)) =
        (if a = i then z A i j k else 0) +
        (if a.val+1 = i.val then z A a j k else 0) := by
    rw [one_vertical a i (slot i) _ rfl (by simp [target]) (lone i j k)]
    congr 1
    · split
      · next h => subst a; rw [replace_current]; rfl
      · rfl
    · split
      · next h => rw [replace_prev a i j k h hij]; rfl
      · rfl
  simp only [boundary, map_add, map_sum, he,
    central_zero _ (target i j k) (by rfl), Finset.sum_const_zero, add_zero,
    Finset.sum_add_distrib]
  simp

/-- If the lower endpoint is just above k, a repeated fₖ makes the
putative preceding coefficient identically zero. -/
theorem repeated (A : Chain m) (j k : Fin m) (hk : k < j) : z A k j k = 0 := by
  let t : Fin m := ⟨k.val+1,by omega⟩
  have e : prev t = k := by ext; simp [prev,t]
  have he : rung k j k (slot t) = rung k j k (Fin.succ 0) := by
    have ht : t.val = k.val+1 := rfl
    simp only [rung, word_slot, word_one, row, ite_eq_left (show k < t ∧ t ≤ j by omega), e]
  unfold z coeff
  rw [(alternatingMapToDual ℚ (V m) (m+2)).map_eq_zero_of_eq _
    (i := slot t) (j := Fin.succ 0) (congrArg φ he) (slot_ne_one t)]
  rfl

theorem vanishing (A : Chain m) (j k : Fin m) {r : ℕ} (hr : depth j k < r)
    (hA : boundary A ∈ filtration m r) (i : Fin m) (hi : bottom j k ≤ i.val)
    (hij : i ≤ j) : z A i j k = 0 := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hv : coeff (target i j k) (boundary A) = 0 := by
      apply detect _ hA
      rw [weight_target i j k hij]
      unfold depth at hr
      omega
    rw [recurrence A i j k hij, Finset.sum_eq_zero, add_zero] at hv
    · exact hv
    intro a _
    split
    · next ha =>
      by_cases hl : bottom j k ≤ a.val
      · exact ih a (by omega) hl (by omega)
      unfold bottom at hi hl
      split at hl
      · next hk =>
        rw [ite_eq_left hk] at hi
        rw [show a = k by omega]
        exact repeated A j k hk
      · omega
    · rfl

theorem obstruction (A : Chain m) (j k : Fin m) {r : ℕ} (hr : depth j k < r)
    (hA : boundary A ∈ filtration m r) : J A j k = 0 := by
  have e := vanishing A j k hr hA j (bottom_le j k) le_rfl
  rwa [z,rung_top] at e

theorem ordered_support (A : Chain m) (j k : Fin m) {r : ℕ}
    (hA : boundary A ∈ filtration m r) (hjk : j < k)
    (hj : J A j k ≠ 0) (hk : J A k j ≠ 0) :
    r ≤ j.val + 1 ∧ j.val + r ≤ k.val := by
  have p := le_of_not_gt fun h => hj (obstruction A j k h hA)
  have q := le_of_not_gt fun h => hk (obstruction A k j h hA)
  simp only [depth,bottom,hjk,ite_true,ite_eq_right hjk.not_gt] at p q
  omega

end Nilsson.Affine
