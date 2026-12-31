module

public import Nilsson.GoldCollision
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Two independent conditional draws and the toggle loss

The success choice is made for a single draw. The two draws use the same
law at fixed outside data and fixed J. An upper bound on the probability
of prescribed edge patterns suffices, even if the successful matching
value and the two colors of the first draw depend arbitrarily on its edges.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Goldfeld
open Finset

/-- select returns the chosen match on success, and none on failure.
Both color and edge are indexed by the positions in the window. -/
structure Draw (I U D : Type*) where
  prob : D → ℝ
  nonneg : ∀ d, 0 ≤ prob d
  select : D → Option U
  color : D → I → ZMod 2
  edge : D → I → ZMod 2

namespace Draw

open scoped Classical
variable {I U D : Type*} (P : Draw I U D)

def selected (u : U) (x : D) : ℝ := if P.select x = some u then P.prob x else 0
def same (x y : D) (s : Finset I) : Prop := ∀ i ∈ s, P.edge y i = P.edge x i
def toggles (x y : D) (J : Finset I) : Prop :=
  ∀ b : ZMod 2, ∃ i ∈ J, P.color x i = b ∧ P.edge y i ≠ P.edge x i

theorem selected_nonneg (u : U) (x : D) : 0 ≤ P.selected u x := by
  unfold selected
  split
  · exact P.nonneg x
  · exact le_rfl

theorem selected_le (u : U) (x : D) : P.selected u x ≤ P.prob x := by
  unfold selected
  split
  · exact le_rfl
  · exact P.nonneg x

variable [Fintype D]

def single (u : U) : ℝ := ∑ x, P.selected u x

/-- Mass of two independent successes with the same tag and both required
changes. The inner sum is over a new draw with the original law. -/
def pair (J : Finset I) (u : U) : ℝ :=
  ∑ x, P.selected u x * ∑ y, if P.toggles x y J then P.selected u y else 0

def positions (J : Finset I) (x : D) (b : ZMod 2) := J.filter (fun i => P.color x i = b)

/-- A success has both colors on at least n members of J. -/
def Balanced (J : Finset I) (n : ℕ) : Prop :=
  ∀ u x, 0 < P.selected u x → ∀ b, n ≤ (P.positions J x b).card

/-- Upper edge estimate from the arithmetic comparison. It is required
for the unconditioned second draw only, before selecting its match. -/
def EdgeBound (J : Finset I) (e : ℝ) : Prop :=
  ∀ s ⊆ J, ∀ x : D, (∑ y, if P.same x y s then P.prob y else 0) ≤
    (1/2 : ℝ)^s.card + e

theorem pair_nonneg (J : Finset I) (u : U) : 0 ≤ P.pair J u := by
  apply sum_nonneg
  intro x _
  refine mul_nonneg (P.selected_nonneg u x) (sum_nonneg fun y _ => ?_)
  split
  · exact P.selected_nonneg u y
  · exact le_rfl

omit [Fintype D] in
private theorem erased_le (J : Finset I) (u : U) (x y : D) :
    P.selected u y - (if P.toggles x y J then P.selected u y else 0) ≤
      (if P.same x y (P.positions J x 0) then P.prob y else 0) +
      (if P.same x y (P.positions J x 1) then P.prob y else 0) := by
  have hn := P.nonneg y
  by_cases h : P.toggles x y J
  · rw [ite_eq_left h, sub_self]
    apply add_nonneg <;> split <;> first | exact hn | exact le_rfl
  rw [ite_eq_right h, sub_zero]
  have miss : ∃ b, P.same x y (P.positions J x b) := by
    by_contra! h'
    apply h
    intro b
    have hh := h' b
    unfold same at hh
    push Not at hh
    obtain ⟨i, hi, he⟩ := hh
    exact ⟨i, (mem_filter.mp hi).1, (mem_filter.mp hi).2, he⟩
  obtain ⟨b,hb⟩ := miss
  refine (P.selected_le u y).trans ?_
  rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) b with rfl | rfl
  · rw [ite_eq_left hb]
    apply le_add_of_nonneg_right
    split <;> first | exact hn | exact le_rfl
  · rw [ite_eq_left hb]
    apply le_add_of_nonneg_left
    split <;> first | exact hn | exact le_rfl

/-- Exact two-color union bound after fixing the first draw. -/
theorem loss {J : Finset I} {n : ℕ} {e : ℝ}
    (hb : P.Balanced J n) (he : P.EdgeBound J e) (u : U) :
    P.single u ^ 2 - P.pair J u ≤ 2*((1/2 : ℝ)^n + e) * P.single u := by
  unfold single pair
  rw [pow_two, sum_mul, ← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro x _
  rw [← mul_sub, mul_comm (2*((1/2 : ℝ)^n + e))]
  rcases (P.selected_nonneg u x).eq_or_lt with h | h
  · simp [← h]
  apply mul_le_mul_of_nonneg_left _ h.le
  have hm (b : ZMod 2) :
      (∑ y, if P.same x y (P.positions J x b) then P.prob y else 0) ≤
        (1/2 : ℝ)^n + e := by
    refine (he _ (filter_subset _ _) x).trans ?_
    exact add_le_add_left (pow_le_pow_of_le_one (by positivity) (by norm_num) (hb u x h b)) _
  rw [← sum_sub_distrib, two_mul]
  exact (sum_le_sum fun y _ => P.erased_le J u x y).trans
    (by rw [sum_add_distrib]; exact add_le_add (hm 0) (hm 1))

end Draw


namespace Window
variable {Ω I : Type*} {U D : Ω → Type*} [DecidableEq I]
  [Fintype Ω] [∀ o, Fintype (U o)] [∀ o, Fintype (D o)]
  (W : Window I U) (k : ℕ) (P : ∀ o, Finset I → Draw I (U o) (D o))

def oneDraw (o : Ω) (u : U o) (J : Finset I) := (P o J).single u
def twoDraws (o : Ω) (u : U o) (J : Finset I) := (P o J).pair J u

theorem failure {n : ℕ} {e M : ℝ} (he : 0 ≤ e)
    (hb : ∀ o, ∀ J ∈ (W.slots o).powersetCard k, (P o J).Balanced J n)
    (hedge : ∀ o, ∀ J ∈ (W.slots o).powersetCard k, (P o J).EdgeBound J e)
    (hm : W.mass k (oneDraw P) ≤ M) :
    W.mass k (fun o u J => oneDraw P o u J ^ 2 - twoDraws P o u J) ≤
      2*((1/2 : ℝ)^n + e) * M := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 2*((1/2 : ℝ)^n + e) by positivity))
  unfold mass
  simp only [mul_sum]
  apply sum_le_sum
  intro o _
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro J hJ
  refine (mul_le_mul_of_nonneg_left
    ((P o J).loss (hb o J hJ) (hedge o J hJ) u) (W.coeff_nonneg k o u J)).trans_eq ?_
  exact mul_left_comm _ _ _

variable {K : Type*} [Field K] [CharZero K] {O : Subring K} {ρ : O →+* ZMod 2}
  {Γ G : Type*} [Mul Γ] [Fintype G]

/-- The finite vertical pairing step with explicit constants. The output is
the unweighted mass of pairs with a common matching value and both colors
toggled. In particular it is positive whenever c²/B exceeds the loss term. -/
theorem vertical_pair (R : Ω → Reference O Γ G) [∀ o, Finite (R o).space]
    (hρ : Residue ρ) (encode : ∀ o, U o ↪ ↥((R o).matchSet hρ))
    {n : ℕ} {B L c e M : ℝ} (hB : 0 < B) (hL : 0 < L) (hc : 0 ≤ c) (he : 0 ≤ e)
    (budget : (∑ o, W.μ o * (Nat.card (R o).space : ℝ)^2) ≤ B)
    (hm : c ≤ W.mass k (oneDraw P)) (hm' : W.mass k (oneDraw P) ≤ M)
    (hd : ∀ o u J, 0 < twoDraws P o u J → weight k (W.slots o) (W.zeros o u) J ≤ L)
    (hb : ∀ o, ∀ J ∈ (W.slots o).powersetCard k, (P o J).Balanced J n)
    (hedge : ∀ o, ∀ J ∈ (W.slots o).powersetCard k, (P o J).EdgeBound J e) :
    (c^2/B - 2*((1/2 : ℝ)^n + e) * M) / L ≤ W.raw k (twoDraws P) :=
  Reference.vertical_collision W k R hρ encode _ _ hB hL hc budget hm
    (fun o u J => (P o J).pair_nonneg J u) hd (W.failure k P he hb hedge hm')

end Window
end Nilsson.Goldfeld
end

