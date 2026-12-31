module

public import Nilsson.Twists
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Conditional sampling without a uniformity assumption. -/
@[expose] public section
noncomputable section
namespace Nilsson.Sampling
open Module Filter Topology
open scoped Classical

variable {α X : Type*}

def mass [Fintype α] (w : α → ℝ) (P : α → Prop) : ℝ :=
  ∑ a, if P a then w a else 0

def deviation [Fintype α] (w : α → ℝ) : ℝ :=
  ∑ a, max (w a - (∑ i, w i) / Fintype.card α) 0

lemma mass_le [Fintype α] (w : α → ℝ) (P : α → Prop) :
    mass w P ≤ Nat.card {i // P i} * ((∑ i, w i) / (Fintype.card α : ℝ)) + deviation w := by
  let c := (∑ i, w i) / (Fintype.card α : ℝ)
  have he : (Nat.card {i // P i} : ℝ) * c = ∑ i, if P i then c else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  unfold mass deviation
  rw [he, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : P i
  · rw [ite_eq_left h, ite_eq_left h, ← sub_le_iff_le_add']
    exact le_max_left _ _
  · rw [ite_eq_right h, ite_eq_right h, zero_add]
    exact le_max_right _ _

structure Cell (X : Type*) where
  V : Type
  A : Type
  W : Type
  [gv : AddCommGroup V]
  [ga : AddCommGroup A]
  [gw : AddCommGroup W]
  [mv : Module (ZMod 2) V]
  [ma : Module (ZMod 2) A]
  [mw : Module (ZMod 2) W]
  [fv : Finite V]
  [fa : Finite A]
  [fw : Finite W]
  p : V →ₗ[ZMod 2] A
  T : V →ₗ[ZMod 2] W
  w : (A →ₗ[ZMod 2] W) → ℝ
  pos : ∀ u, 0 ≤ w u
  label : (A →ₗ[ZMod 2] W) → X

attribute [local instance] Cell.gv Cell.ga Cell.gw Cell.mv Cell.ma Cell.mw Cell.fv Cell.fa Cell.fw

namespace Cell
variable (C : Cell X)
abbrev Maps := C.A →ₗ[ZMod 2] C.W

local instance finiteMaps : Finite C.Maps :=
  Finite.of_injective (fun f : C.Maps => (f : C.A → C.W)) DFunLike.coe_injective

local instance mapsFT : Fintype C.Maps := Fintype.ofFinite _

def bad (u : C.Maps) : Prop :=
  finrank (ZMod 2) (LinearMap.range (C.T + u.comp C.p)) <
    min (finrank (ZMod 2) C.V) (finrank (ZMod 2) C.W)

def gap : ℕ := Nat.dist (finrank (ZMod 2) C.V) (finrank (ZMod 2) C.W)
def regular (d : ℕ) : Prop := Set.InjOn C.T (LinearMap.ker C.p : Set C.V) ∧ d ≤ C.gap
def total : ℝ := ∑ u : C.Maps, C.w u
def failed : ℝ := mass (α := C.Maps) C.w C.bad
def tv : ℝ := deviation (α := C.Maps) C.w
def inside (s : Set X) : ℝ := mass (α := C.Maps) C.w (fun u => C.label u ∈ s)

theorem failed_le : C.failed ≤ C.total :=
  Finset.sum_le_sum fun u _ => by split <;> first | exact le_rfl | exact C.pos u

theorem regular_le (d : ℕ) (h : C.regular d) :
    C.failed ≤ C.total * (1/2 : ℝ)^d + C.tv := by
  refine (mass_le (α := C.Maps) C.w C.bad).trans (add_le_add_left ?_ _)
  have ht : 0 ≤ C.total := Finset.sum_nonneg fun u _ => C.pos u
  have hc : (0 : ℝ) < Fintype.card C.Maps := by exact_mod_cast Fintype.card_pos
  have hn : (Nat.card {u // C.bad u} : ℝ) * 2^d ≤ Fintype.card C.Maps := by
    have hg : Nat.card {u // C.bad u} * 2^C.gap ≤ Nat.card C.Maps :=
      binary_conditional_rank_bound C.p C.T h.1
    have hr := (Nat.mul_le_mul_left (Nat.card {u // C.bad u})
      (Nat.pow_le_pow_right (by decide : 0 < 2) h.2)).trans hg
    rw [Nat.card_eq_fintype_card (α := C.Maps)] at hr
    exact_mod_cast hr
  change _ * (C.total / _) ≤ _
  rw [div_pow, one_pow, ← mul_div_assoc, ← mul_div_assoc, mul_one, div_le_div_iff₀ hc (by positivity)]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_left hn ht

theorem escape (s : Set X) (h : ∀ u, 0 < C.w u → ¬ C.bad u → C.label u ∈ s) :
    C.total ≤ C.failed + C.inside s := by
  unfold total failed inside mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro u _
  have hp := C.pos u
  by_cases hb : C.bad u
  · rw [ite_eq_left hb]
    split <;> simp [hp]
  rw [ite_eq_right hb, zero_add]
  split
  · exact le_rfl
  · exact le_of_not_gt fun hu => by exact ‹C.label u ∉ s› (h u hu hb)
end Cell

/-- A finite mixture of conditioning cells, with joint masses summing to one. -/
structure Batch (X : Type*) where
  n : ℕ
  cell : Fin n → Cell X
  normalized : ∑ i, (cell i).total = 1

namespace Batch
variable (B : Batch X)
def failure := ∑ i, (B.cell i).failed
def loss (d : ℕ) := ∑ i, if (B.cell i).regular d then (B.cell i).tv else (B.cell i).total
def inside (s : Set X) := ∑ i, (B.cell i).inside s

theorem bound (d : ℕ) : B.failure ≤ (1/2 : ℝ)^d + B.loss d := by
  have he : (1/2 : ℝ)^d = ∑ i, (B.cell i).total * (1/2 : ℝ)^d := by
    rw [← Finset.sum_mul, B.normalized, one_mul]
  unfold failure loss
  conv_rhs => lhs; rw [he]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  split
  · exact (B.cell i).regular_le d ‹_›
  · have ht : 0 ≤ (B.cell i).total := Finset.sum_nonneg fun u _ => (B.cell i).pos u
    exact (B.cell i).failed_le.trans (le_add_of_nonneg_left (by positivity))

theorem failure_tends_to_zero (b : ℕ → Batch X) (d : ℕ → ℕ)
    (hd : Tendsto d atTop atTop)
    (hl : Tendsto (fun n => (b n).loss (d n)) atTop (𝓝 0)) :
    Tendsto (fun n => (b n).failure) atTop (𝓝 0) := by
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)).comp hd
  refine squeeze_zero (fun n => ?_) (fun n => (b n).bound (d n)) (by simpa using hp.add hl)
  apply Finset.sum_nonneg
  intro i _
  exact Finset.sum_nonneg fun u _ => by split <;> first | exact le_rfl | exact ((b n).cell i).pos u

theorem infinitely_many (b : ℕ → Batch X) (d : ℕ → ℕ)
    (hd : Tendsto d atTop atTop)
    (hl : Tendsto (fun n => (b n).loss (d n)) atTop (𝓝 0))
    (esc : ∀ s : Set X, s.Finite → Tendsto (fun n => (b n).inside s) atTop (𝓝 0))
    (P : X → Prop)
    (transfer : ∀ n i, ∀ u, 0 < ((b n).cell i).w u → ¬ ((b n).cell i).bad u →
      P (((b n).cell i).label u)) :
    Set.Infinite {x | P x} := by
  intro hf
  let s := {x | P x}
  have ht := (failure_tends_to_zero b d hd hl).add (esc s hf)
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (show (0:ℝ)+0 < 1 by norm_num))).exists
  apply (not_le_of_gt hn)
  change 1 ≤ (b n).failure + (b n).inside s
  rw [← (b n).normalized, failure, inside, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => ((b n).cell i).escape s (transfer n i)

end Batch
end Nilsson.Sampling
