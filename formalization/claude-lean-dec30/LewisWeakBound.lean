import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# LewisWeakBound

This file formalizes the finite combinatorial core of the weak (1,1) step in
Lemma `nl:obst` of the manuscript (exceptional edges plus Chebyshev).

The states form a finite type `I` and the edge labels a finite type `E`. The
endpoint maps are `s t : E → I`, and the masses are `π ≥ 0` on states and
`ν ≥ 0` on edges. The incidence bound is `∑_{e ∋ i} ν_e ≤ 8 π_i`.

The obstacle decomposition `f = g + U u` is not constructed here. That requires
the contraction and stationarity argument. Its two consequences are taken as
explicit hypotheses:
* `∑ π g² ≤ λ ∑ π |f|`;
* `λ π{u ≠ 0} ≤ ∑ π |f|`.

The transforms are likewise taken as hypotheses:
* `∑ ν G² ≤ ∑ π g²`, the `L₂` bound for the transform `G` of `g`;
* `F = G` on edges whose endpoints both avoid `support u`.

The optional part, deriving the hypotheses on `g` and `u` for signed `f` from
the positive and negative obstacle decompositions, is NOT formalized here.
-/

open Finset

namespace LewisWeakBound

variable {I E : Type*} [Fintype I] [Fintype E] [DecidableEq I]

/-- Incidence counting: the edges touching `support u` carry `ν`-mass
at most `8 π(support u)`. -/
lemma bad_mass (s t : E → I) (π : I → ℝ) (ν : E → ℝ) (hν : ∀ e, 0 ≤ ν e)
    (hinc : ∀ i, ∑ e ∈ univ.filter (fun e => s e = i ∨ t e = i), ν e ≤ 8 * π i)
    (u : I → ℝ) :
    ∑ e ∈ univ.filter (fun e => u (s e) ≠ 0 ∨ u (t e) ≠ 0), ν e
      ≤ 8 * ∑ i ∈ univ.filter (fun i => u i ≠ 0), π i := by
  set S := univ.filter (fun i => u i ≠ 0) with hS
  have h1 : ∑ e ∈ univ.filter (fun e => u (s e) ≠ 0 ∨ u (t e) ≠ 0), ν e
      ≤ ∑ i ∈ S, ∑ e ∈ univ.filter (fun e => s e = i ∨ t e = i), ν e := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro e _
    have hnn : ∀ i ∈ S, 0 ≤ (if s e = i ∨ t e = i then ν e else 0) := by
      intro i _
      split_ifs
      · exact hν e
      · exact le_refl 0
    split_ifs with h
    · rcases h with h | h
      · have hs : s e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        have := Finset.single_le_sum hnn hs
        rw [if_pos (Or.inl rfl)] at this
        exact this
      · have hs : t e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        have := Finset.single_le_sum hnn hs
        rw [if_pos (Or.inr rfl)] at this
        exact this
    · exact Finset.sum_nonneg hnn
  calc _ ≤ _ := h1
    _ ≤ ∑ i ∈ S, 8 * π i := Finset.sum_le_sum (fun i _ => hinc i)
    _ = 8 * ∑ i ∈ S, π i := by rw [Finset.mul_sum]

/-- Scope: this is the finite weak (1,1) exceptional-edge estimate with explicit
constant 9. The hypotheses on `g` and `u` (obstacle decomposition consequences)
and on `F` and `G` (the `L₂` bound and locality) are assumed as stated in the
module docstring. -/
theorem weak_bound (s t : E → I) (π : I → ℝ) (ν : E → ℝ)
    (_hπ : ∀ i, 0 ≤ π i) (hν : ∀ e, 0 ≤ ν e)
    (hinc : ∀ i, ∑ e ∈ univ.filter (fun e => s e = i ∨ t e = i), ν e ≤ 8 * π i)
    (f g u : I → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hg : ∑ i, π i * g i ^ 2 ≤ lam * ∑ i, π i * |f i|)
    (hu : lam * ∑ i ∈ univ.filter (fun i => u i ≠ 0), π i ≤ ∑ i, π i * |f i|)
    (F G : E → ℝ)
    (hG : ∑ e, ν e * G e ^ 2 ≤ ∑ i, π i * g i ^ 2)
    (hFG : ∀ e, u (s e) = 0 → u (t e) = 0 → F e = G e) :
    lam * ∑ e ∈ univ.filter (fun e => lam < |F e|), ν e ≤ 9 * ∑ i, π i * |f i| := by
  have hbad := bad_mass s t π ν hν hinc u
  -- split the exceptional set of `F` into bad edges and exceptional edges of `G`
  have hsplit : ∑ e ∈ univ.filter (fun e => lam < |F e|), ν e
      ≤ ∑ e ∈ univ.filter (fun e => u (s e) ≠ 0 ∨ u (t e) ≠ 0), ν e
        + ∑ e ∈ univ.filter (fun e => lam < |G e|), ν e := by
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro e _
    have h0 : 0 ≤ (if lam < |G e| then ν e else 0) := by
      split_ifs
      · exact hν e
      · exact le_refl 0
    have h0' : 0 ≤ (if u (s e) ≠ 0 ∨ u (t e) ≠ 0 then ν e else 0) := by
      split_ifs
      · exact hν e
      · exact le_refl 0
    by_cases hF : lam < |F e|
    · rw [if_pos hF]
      by_cases hb : u (s e) ≠ 0 ∨ u (t e) ≠ 0
      · rw [if_pos hb]; linarith
      · have h1 : u (s e) = 0 := by
          by_contra h; exact hb (Or.inl h)
        have h2 : u (t e) = 0 := by
          by_contra h; exact hb (Or.inr h)
        have hG' : lam < |G e| := by rw [← hFG e h1 h2]; exact hF
        rw [if_pos hG']; linarith
    · rw [if_neg hF]; linarith
  -- Chebyshev on the exceptional edges of `G`
  have hcheb : lam ^ 2 * ∑ e ∈ univ.filter (fun e => lam < |G e|), ν e
      ≤ ∑ e, ν e * G e ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ e ∈ univ.filter (fun e => lam < |G e|), lam ^ 2 * ν e
        ≤ ∑ e ∈ univ.filter (fun e => lam < |G e|), ν e * G e ^ 2 := by
          apply Finset.sum_le_sum
          intro e he
          have h := (Finset.mem_filter.mp he).2
          have h3 : lam * lam < |G e| * |G e| := mul_self_lt_mul_self hlam.le h
          have h4 : |G e| * |G e| = G e ^ 2 := by rw [← sq, sq_abs]
          have h5 : lam ^ 2 ≤ G e ^ 2 := by
            rw [sq, ← h4]; exact le_of_lt h3
          calc lam ^ 2 * ν e ≤ G e ^ 2 * ν e := mul_le_mul_of_nonneg_right h5 (hν e)
            _ = ν e * G e ^ 2 := by ring
      _ ≤ ∑ e, ν e * G e ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun e _ _ => mul_nonneg (hν e) (sq_nonneg _))
  have hc2 : lam * ∑ e ∈ univ.filter (fun e => lam < |G e|), ν e
      ≤ ∑ i, π i * |f i| := by
    have h : lam * (lam * ∑ e ∈ univ.filter (fun e => lam < |G e|), ν e)
        ≤ lam * ∑ i, π i * |f i| := by
      have : lam * (lam * ∑ e ∈ univ.filter (fun e => lam < |G e|), ν e)
          = lam ^ 2 * ∑ e ∈ univ.filter (fun e => lam < |G e|), ν e := by ring
      rw [this]; linarith
    exact le_of_mul_le_mul_left h hlam
  have e1 := mul_le_mul_of_nonneg_left hsplit hlam.le
  have e2 := mul_le_mul_of_nonneg_left hbad hlam.le
  nlinarith [e1, e2, hu, hc2]

end LewisWeakBound

-- Principal theorem: the finite weak (1,1) exceptional-edge bound with constant 9.
#print axioms LewisWeakBound.weak_bound
