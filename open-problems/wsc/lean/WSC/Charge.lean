import WSC.Plan

/-!
# Charging an oscillation to its earlier index

The charge of an index is at most its weight. An index can be charged
only when the scalar sequence varies before the next index of this trace.
The final term reserves the full weight for any future variation.
-/
noncomputable section
open Set Filter
namespace WSC

def mass : Trace → ℝ
| [] => 0
| (_,w)::x => mass x + (w : ℝ)

def lastWeight : Trace → ℝ
| [] => 0
| (_,w)::_ => (w : ℝ)

def score (f : ℕ → ℝ) : Trace → ℝ
| [] => 0
| (i,w)::x => score f x + (w : ℝ)*f i

def Changes (f : ℕ → ℝ) (η : ℝ) (i t : ℕ) : Prop :=
  ∃ j, i ≤ j ∧ j ≤ t ∧ η ≤ |f i - f j|

open scoped Classical in
def debit (f : ℕ → ℝ) (η : ℝ) (i t : ℕ) (w : ℚ≥0) : ℝ :=
  if Changes f η i t then (w : ℝ) else 0

def cost (f : ℕ → ℝ) (η : ℝ) : Trace → ℕ → ℝ
| [], _ => 0
| (i,w)::x, t => cost f η x i + debit f η i t w

def charge (f : ℕ → ℝ) (η : ℝ) : Trace → ℝ
| [] => 0
| (i,w)::x => cost f η x i + (w : ℝ)

variable {f : ℕ → ℝ} {η : ℝ} {i t b : ℕ} {w : ℚ≥0} {x y : Trace}

theorem mass_append (x y : Trace) : mass (x ++ y) = mass y + mass x := by
  induction x with
  | nil => simp [mass]
  | cons a x ih =>
    obtain ⟨i,w⟩ := a
    simp [mass,ih,add_assoc]

theorem mass_nonneg (x : Trace) : 0 ≤ mass x := by
  induction x with
  | nil => exact le_rfl
  | cons a x ih => exact add_nonneg ih (NNRat.cast_nonneg a.2)

theorem last_append {e : ℝ} (hx : lastWeight x ≤ e) (hy : lastWeight y ≤ e) :
    lastWeight (x ++ y) ≤ e := by
  cases x with
  | nil => exact hy
  | cons a x => exact hx

theorem debit_bounds (f : ℕ → ℝ) (η : ℝ) (i t : ℕ) (w : ℚ≥0) :
    0 ≤ debit f η i t w ∧ debit f η i t w ≤ (w : ℝ) := by
  unfold debit
  split <;> simp [NNRat.cast_nonneg]

theorem cost_mono (f : ℕ → ℝ) (η : ℝ) (x : Trace) : Monotone (cost f η x) := by
  intro t t' htt'
  cases x with
  | nil => exact le_rfl
  | cons a x =>
    obtain ⟨i,w⟩ := a
    rw [cost,cost]
    apply add_le_add_right
    by_cases h : Changes f η i t
    · have h' : Changes f η i t' := by
        obtain ⟨j,hj,hjt,he⟩ := h
        exact ⟨j,hj,hjt.trans htt',he⟩
      simp [debit,h,h']
    · rw [show debit f η i t w = 0 by simp [debit,h]]
      exact (debit_bounds _ _ _ _ _).1

theorem cost_le (f : ℕ → ℝ) (η : ℝ) (x : Trace) (t : ℕ) :
    cost f η x t ≤ charge f η x := by
  cases x with
  | nil => exact le_rfl
  | cons a x => exact add_le_add_right (debit_bounds _ _ _ _ _).2 _

theorem charge_le (f : ℕ → ℝ) (η : ℝ) (x : Trace) : charge f η x ≤ mass x := by
  induction x with
  | nil => exact le_rfl
  | cons a x ih =>
    exact add_le_add_left ((cost_le f η x a.1).trans ih) _

theorem cost_append (f : ℕ → ℝ) (η : ℝ) (y x : Trace) (t : ℕ) :
    cost f η (y ++ x) t ≤ charge f η x + cost f η y t := by
  induction y generalizing t with
  | nil => simpa [cost] using cost_le f η x t
  | cons a y ih =>
    obtain ⟨i,w⟩ := a
    rw [List.cons_append, cost,cost,← add_assoc]
    exact add_le_add_left (ih i) _

theorem charge_append (f : ℕ → ℝ) (η : ℝ) (y x : Trace) :
    charge f η (y ++ x) ≤ charge f η x + charge f η y := by
  cases y with
  | nil => simp [charge]
  | cons a y =>
    obtain ⟨i,w⟩ := a
    rw [List.cons_append, charge,charge,← add_assoc]
    exact add_le_add_left (cost_append f η y x i) _

def Osc (f : ℕ → ℝ) (η : ℝ) (b t : ℕ) : Prop :=
  ∃ i ∈ Ioc b t, ∃ j ∈ Ioc b t, η ≤ |f i - f j|

theorem quiet_cost {z : ℕ} (h : ¬Osc f η b t) (hz : z ≤ t)
    (hx : ∀ a ∈ x, a.1 ∈ Ioc b t) : cost f η x z = 0 := by
  induction x generalizing z with
  | nil => rfl
  | cons a x ih =>
    obtain ⟨i,w⟩ := a
    have hi : i ∈ Ioc b t := hx _ List.mem_cons_self
    have he : ¬Changes f η i z := by
      rintro ⟨j,hij,hj,he⟩
      exact h ⟨i,hi,j,⟨hi.1.trans_le hij,hj.trans hz⟩,he⟩
    rw [cost, ih hi.2 (fun a ha ↦ hx a (List.mem_cons_of_mem _ ha))]
    simp [debit,he]

theorem quiet_charge (h : ¬Osc f η b t)
    (hx : ∀ a ∈ x, a.1 ∈ Ioc b t) : charge f η x = lastWeight x := by
  cases x with
  | nil => rfl
  | cons a x =>
    obtain ⟨i,w⟩ := a
    have hi : i ∈ Ioc b t := hx _ List.mem_cons_self
    rw [charge,quiet_cost h hi.2 (fun a ha ↦ hx a (List.mem_cons_of_mem _ ha)),zero_add]
    rfl

theorem scalar_debit {r : ℝ} (hr : 0 ≤ r) (hrw : r ≤ w) (hi : i ≤ t)
    (hη : 0 < η) (hf : ∀ i, |f i| ≤ 1) :
    |r*(f i - f t)| ≤ r*η + 2*debit f η i t w := by
  rw [abs_mul, abs_of_nonneg hr]
  by_cases hc : Changes f η i t
  · have hh : |f i - f t| ≤ 2 := (abs_sub _ _).trans (by linarith [hf i,hf t])
    rw [debit, if_pos hc]
    linarith [mul_nonneg hr hη.le,mul_le_mul_of_nonneg_left hh hr]
  · have hh : |f i - f t| ≤ η := le_of_not_ge (fun he ↦ hc ⟨t,hi,le_rfl,he⟩)
    rw [debit, if_neg hc,mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_left hh hr

end WSC
