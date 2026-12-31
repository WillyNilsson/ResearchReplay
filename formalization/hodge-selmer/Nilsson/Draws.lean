module

public import Nilsson.BinaryBound
public import Nilsson.InertRank
import Mathlib.Tactic.Linarith

/-! Mixtures of labelled samples. Different twists may give exactly
the same matrix. Only the joint law of the maps enters the error bound,
while escape is measured on the original labels. -/
@[expose] public section
noncomputable section
namespace Nilsson.Sampling
open Module LinearMap Filter Topology
open scoped Classical
open Binary (F)
variable {X : Type*}

structure Draw (X : Type*) where
  Ω : Type
  V : Type
  A : Type
  W : Type
  [samples : Fintype Ω]
  [gv : AddCommGroup V]
  [ga : AddCommGroup A]
  [gw : AddCommGroup W]
  [mv : Module F V]
  [ma : Module F A]
  [mw : Module F W]
  [fv : Finite V]
  [fa : Finite A]
  [fw : Finite W]
  p : V →ₗ[F] A
  T : V →ₗ[F] W
  perturb : Ω → (A →ₗ[F] W)
  weight : Ω → ℝ
  pos : ∀ a, 0 ≤ weight a
  label : Ω → X

attribute [local instance] Draw.samples Draw.gv Draw.ga Draw.gw Draw.mv Draw.ma Draw.mw
  Draw.fv Draw.fa Draw.fw

namespace Draw
variable (C : Draw X)
abbrev Maps := C.A →ₗ[F] C.W

local instance finiteMaps : Finite C.Maps :=
  Finite.of_injective (fun f : C.Maps => ⇑f) DFunLike.coe_injective
local instance mapsFT : Fintype C.Maps := Fintype.ofFinite _
local instance dualFT : Fintype (Dual F C.Maps) := by
  let : Finite (Dual F C.Maps) :=
    Finite.of_injective (fun f : Dual F C.Maps => ⇑f) DFunLike.coe_injective
  exact Fintype.ofFinite _

def bad (u : C.Maps) : Prop :=
  finrank F (range (C.T + u.comp C.p)) < min (finrank F C.V) (finrank F C.W)
def gap := Nat.dist (finrank F C.V) (finrank F C.W)
def regular (d : ℕ) := Set.InjOn C.T (ker C.p : Set C.V) ∧ d ≤ C.gap
def total := ∑ x, C.weight x
def failed := mass C.weight (fun x => C.bad (C.perturb x))
def inside (s : Set X) := mass C.weight (fun x => C.label x ∈ s)
def tv := deviation (α := C.Maps) (Binary.push C.perturb C.weight)
def spectral (d : ℕ) := Binary.cost (B := C.Maps) C.perturb C.weight d
def loss (d : ℕ) := if C.regular d then min C.tv (C.spectral d) else C.total

theorem regular_count (d : ℕ) (h : C.regular d) :
    Nat.card {u // C.bad u} * 2^d ≤ Nat.card C.Maps :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) h.2)).trans
    (binary_conditional_rank_bound C.p C.T h.1)

theorem by_spectrum (d : ℕ) (h : C.regular d) :
    C.failed ≤ (1/2:ℝ)^d * C.total + C.spectral d :=
  Binary.weighted_event (B := C.Maps) C.perturb C.weight C.pos C.bad d (C.regular_count d h)

theorem by_variation (d : ℕ) (h : C.regular d) :
    C.failed ≤ (1/2:ℝ)^d * C.total + C.tv := by
  have hh := mass_le (α := C.Maps) (Binary.push C.perturb C.weight) C.bad
  rw [Binary.push_mass,Binary.push_total] at hh
  refine hh.trans (add_le_add_left ?_ _)
  have ht : 0 ≤ C.total := Finset.sum_nonneg fun x _ => C.pos x
  have hc : (0:ℝ) < Fintype.card C.Maps := by exact_mod_cast Fintype.card_pos
  have hg := C.regular_count d h
  rw [Nat.card_eq_fintype_card (α := C.Maps)] at hg
  have hn : (Nat.card {u // C.bad u} : ℝ) * 2^d ≤ Fintype.card C.Maps :=
    by exact_mod_cast hg
  change _ * (C.total / _) ≤ _
  rw [div_pow,one_pow,← mul_div_assoc,div_mul_eq_mul_div,one_mul,
    div_le_div_iff₀ hc (by positivity)]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_left hn ht

theorem estimate (d : ℕ) : C.failed ≤ (1/2:ℝ)^d * C.total + C.loss d := by
  unfold loss
  split
  · rw [add_min]
    exact le_min (C.by_variation d ‹_›) (C.by_spectrum d ‹_›)
  have h : C.failed ≤ C.total :=
    Finset.sum_le_sum fun x _ => by split <;> first | exact le_rfl | exact C.pos x
  have ht : 0 ≤ C.total := Finset.sum_nonneg fun x _ => C.pos x
  exact h.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) ht))

theorem cover (s : Set X)
    (h : ∀ x, 0 < C.weight x → ¬ C.bad (C.perturb x) → C.label x ∈ s) :
    C.total ≤ C.failed + C.inside s := by
  unfold total failed inside mass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have hp := C.pos x
  by_cases hb : C.bad (C.perturb x)
  · rw [ite_eq_left hb]
    split <;> simp [hp]
  rw [ite_eq_right hb,zero_add]
  split
  · exact le_rfl
  · exact le_of_not_gt fun hu => by exact ‹C.label x ∉ s› (h x hu hb)
end Draw

structure Mixture (X : Type*) where
  n : ℕ
  cell : Fin n → Draw X
  normalized : ∑ i, (cell i).total = 1

namespace Mixture
variable (M : Mixture X)
def failure := ∑ i, (M.cell i).failed
def loss (d : ℕ) := ∑ i, (M.cell i).loss d
def inside (s : Set X) := ∑ i, (M.cell i).inside s

theorem bound (d : ℕ) : M.failure ≤ (1/2:ℝ)^d + M.loss d := by
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => (M.cell i).estimate d
  rwa [Finset.sum_add_distrib,← Finset.mul_sum,M.normalized,mul_one] at hh

theorem many (d : ℕ) (s : Set X)
    (transfer : ∀ i x, 0 < (M.cell i).weight x →
      ¬ (M.cell i).bad ((M.cell i).perturb x) → (M.cell i).label x ∈ s) :
    1 - ((1/2:ℝ)^d + M.loss d) ≤ M.inside s := by
  have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => (M.cell i).cover s (transfer i)
  rw [M.normalized,Finset.sum_add_distrib] at hh
  exact sub_le_iff_le_add'.mpr (hh.trans (add_le_add_left (M.bound d) _))

theorem failure_tends_to_zero (b : ℕ → Mixture X) (d : ℕ → ℕ)
    (hd : Tendsto d atTop atTop)
    (hl : Tendsto (fun n => (b n).loss (d n)) atTop (𝓝 0)) :
    Tendsto (fun n => (b n).failure) atTop (𝓝 0) := by
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)).comp hd
  refine squeeze_zero (fun n => ?_) (fun n => (b n).bound (d n)) (by simpa using hp.add hl)
  apply Finset.sum_nonneg
  intro i _
  exact Finset.sum_nonneg fun x _ => by split <;> first | exact le_rfl | exact ((b n).cell i).pos x

/-- Labels need not be determined by the output matrix. The mass
inside a finite set is computed on the samples, even if they collide. -/
theorem infinitely_many (b : ℕ → Mixture X) (d : ℕ → ℕ)
    (hd : Tendsto d atTop atTop)
    (hl : Tendsto (fun n => (b n).loss (d n)) atTop (𝓝 0))
    (esc : ∀ s : Set X, s.Finite → Tendsto (fun n => (b n).inside s) atTop (𝓝 0))
    (P : X → Prop)
    (transfer : ∀ n i x, 0 < ((b n).cell i).weight x →
      ¬ ((b n).cell i).bad (((b n).cell i).perturb x) →
        P (((b n).cell i).label x)) : Set.Infinite {x | P x} := by
  intro hf
  let s := {x | P x}
  have ht := (failure_tends_to_zero b d hd hl).add (esc s hf)
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (show (0:ℝ)+0 < 1 by norm_num))).exists
  apply (not_le_of_gt hn)
  change 1 ≤ (b n).failure + (b n).inside s
  rw [← (b n).normalized,failure,inside,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => ((b n).cell i).cover s (transfer n i)

end Mixture
end Nilsson.Sampling
