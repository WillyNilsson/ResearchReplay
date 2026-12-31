import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# FivefoldJet

Finite arithmetic behind the three backward-pair cases in "Testing every backward pair".

Model:
* `ι` indexes the curve factors, with degree differences `d : ι → ℤ`.
* `G` is the group (with distinguished `0`). `idx : G → ι` is the factor `i(g)`.
  `S` indexes the fixed curves `s` of each `g`.
* `e : G → S → ℤ` are twist differences, assumed in `[-3,3]`.
* `D_g = d_{i(g)} + 1`.

The ambient Euler expression `(1/16)(∏(d_i+1) + (1/2) Σ_{g≠0} Σ_s D_g (-1)^{e_{g,s}})`
is modelled after multiplication by 32 as `ambient32`.

The jet terms are `D_g Σ_{0 ≤ j < -e, j+e even} C(j+3,3)`. The Euler equality
"ambient = jet sum" is `ambient32 = 32 * jetSum`.

We do not claim that Euler vanishing alone proves fullness. We also do not verify the
22,366 rows; we only record the count identity `19213 + 2111 + 1042 = C(212,2)`.
-/

namespace FivefoldJet

open Finset

variable {ι G S : Type*} [Fintype ι] [Fintype G] [Fintype S] [DecidableEq G] [Zero G]

/-- The sign `(-1)^e` for an integer `e`. -/
def sgn (e : ℤ) : ℤ := (-1) ^ e.natAbs

/-- `D_g = d_{i(g)} + 1`. -/
def Dg (d : ι → ℤ) (idx : G → ι) (g : G) : ℤ := d (idx g) + 1

/-- The invariant normal jet term `D * Σ_{0 ≤ j < -e, j+e even} C(j+3,3)`. -/
def jetTerm (D e : ℤ) : ℤ :=
  D * ∑ j ∈ (Finset.range (-e).toNat).filter (fun j : ℕ => ((j : ℤ) + e) % 2 = 0),
    (((j + 3).choose 3 : ℕ) : ℤ)

/-- Total jet sum over `g ≠ 0` and all fixed curves `s`. -/
def jetSum (d : ι → ℤ) (idx : G → ι) (e : G → S → ℤ) : ℤ :=
  ∑ g ∈ (Finset.univ.erase (0 : G)), ∑ s : S, jetTerm (Dg d idx g) (e g s)

/-- 32 times the ambient Euler characteristic. -/
def ambient32 (d : ι → ℤ) (idx : G → ι) (e : G → S → ℤ) : ℤ :=
  2 * ∏ i, (d i + 1) + ∑ g ∈ (Finset.univ.erase (0 : G)), ∑ s : S, Dg d idx g * sgn (e g s)

/-- Euler equality (ambient = jets), multiplied by 32. -/
def eulerEq (d : ι → ℤ) (idx : G → ι) (e : G → S → ℤ) : Prop :=
  ambient32 d idx e = 32 * jetSum d idx e

/-- Twist bound `-3 ≤ e ≤ 3`. -/
def twistBounded (e : G → S → ℤ) : Prop := ∀ g s, -3 ≤ e g s ∧ e g s ≤ 3

lemma jetTerm_of_ge (D : ℤ) {e : ℤ} (h : -1 ≤ e) : jetTerm D e = 0 := by
  have hempty : (Finset.range (-e).toNat).filter
      (fun j : ℕ => ((j : ℤ) + e) % 2 = 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro x hx hx2
    rw [Finset.mem_range] at hx
    omega
  unfold jetTerm
  rw [hempty, Finset.sum_empty, mul_zero]

lemma jetTerm_one_neg_two : jetTerm 1 (-2) = 1 := by
  have h2 : (-(-2 : ℤ)).toNat = 2 := by rfl
  have hfilter : (Finset.range 2).filter
      (fun j : ℕ => ((j : ℤ) + -2) % 2 = 0) = {0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    omega
  unfold jetTerm
  rw [h2, hfilter, Finset.sum_singleton]
  simp

/-- Case 1 (all `e ≥ -1`): every jet term vanishes, the jet sum is zero, and the
Euler equality forces the ambient Euler expression to be zero. -/
theorem case_all_ge (d : ι → ℤ) (idx : G → ι) (e : G → S → ℤ)
    (_hb : twistBounded e) (hge : ∀ g s, -1 ≤ e g s) :
    (∀ g s, jetTerm (Dg d idx g) (e g s) = 0) ∧ jetSum d idx e = 0 ∧
      (eulerEq d idx e → ambient32 d idx e = 0) := by
  have hterm : ∀ g s, jetTerm (Dg d idx g) (e g s) = 0 :=
    fun g s => jetTerm_of_ge _ (hge g s)
  have hjet : jetSum d idx e = 0 := by
    unfold jetSum
    apply Finset.sum_eq_zero
    intro g _
    apply Finset.sum_eq_zero
    intro s _
    exact hterm g s
  refine ⟨hterm, hjet, ?_⟩
  intro h
  unfold eulerEq at h
  rw [h, hjet]
  ring

/-- Case 2 (all `d_i = -1`): every `D_g = 0`, the product vanishes, all jet terms vanish,
the ambient expression and the jet sum are zero, and Euler equality holds. -/
theorem case_all_d_neg_one [Nonempty ι] (d : ι → ℤ) (idx : G → ι) (e : G → S → ℤ)
    (_hb : twistBounded e) (hd : ∀ i, d i = -1) :
    (∀ g, Dg d idx g = 0) ∧ (∏ i, (d i + 1)) = 0 ∧
      (∀ g s, jetTerm (Dg d idx g) (e g s) = 0) ∧
      ambient32 d idx e = 0 ∧ jetSum d idx e = 0 ∧ eulerEq d idx e := by
  have hD : ∀ g, Dg d idx g = 0 := by
    intro g
    unfold Dg
    rw [hd]
    norm_num
  have hprod : (∏ i, (d i + 1)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary ι))
    rw [hd]
    norm_num
  have hterm : ∀ g s, jetTerm (Dg d idx g) (e g s) = 0 := by
    intro g s
    unfold jetTerm
    rw [hD g, zero_mul]
  have hamb : ambient32 d idx e = 0 := by
    unfold ambient32
    rw [hprod]
    have : ∑ g ∈ (Finset.univ.erase (0 : G)), ∑ s : S, Dg d idx g * sgn (e g s) = 0 := by
      apply Finset.sum_eq_zero
      intro g _
      apply Finset.sum_eq_zero
      intro s _
      rw [hD g, zero_mul]
    rw [this]
    ring
  have hjet : jetSum d idx e = 0 := by
    unfold jetSum
    apply Finset.sum_eq_zero
    intro g _
    apply Finset.sum_eq_zero
    intro s _
    exact hterm g s
  refine ⟨hD, hprod, hterm, hamb, hjet, ?_⟩
  unfold eulerEq
  rw [hamb, hjet]
  ring

/-- Case 3 (all `d_i = 0`, exactly one twist `e_{g0,s0} = -2` with `g0 ≠ 0`, all other
twists for `g ≠ 0` at least `-1`): the jet sum is one. The Euler equality then gives
ambient Euler one, i.e. `ambient32 = 32`. -/
theorem case_all_d_zero (d : ι → ℤ) (idx : G → ι) (e : G → S → ℤ)
    (_hb : twistBounded e) (hd : ∀ i, d i = 0)
    (g0 : G) (s0 : S) (hg0 : g0 ≠ 0) (he0 : e g0 s0 = -2)
    (hrest : ∀ g s, g ≠ 0 → (g, s) ≠ (g0, s0) → -1 ≤ e g s) :
    jetSum d idx e = 1 ∧ (eulerEq d idx e → ambient32 d idx e = 32) := by
  have hD : ∀ g, Dg d idx g = 1 := by
    intro g
    unfold Dg
    rw [hd]
    norm_num
  have hjet : jetSum d idx e = 1 := by
    unfold jetSum
    rw [Finset.sum_eq_single g0]
    · rw [Finset.sum_eq_single s0]
      · rw [hD g0, he0]
        exact jetTerm_one_neg_two
      · intro s _ hs
        exact jetTerm_of_ge _ (hrest g0 s hg0 (fun h => hs (congrArg Prod.snd h)))
      · intro h
        exact absurd (Finset.mem_univ s0) h
    · intro g hg hne
      apply Finset.sum_eq_zero
      intro s _
      exact jetTerm_of_ge _
        (hrest g s (Finset.ne_of_mem_erase hg) (fun h => hne (congrArg Prod.fst h)))
    · intro h
      exact absurd (Finset.mem_erase.mpr ⟨hg0, Finset.mem_univ _⟩) h
  refine ⟨hjet, ?_⟩
  intro h
  unfold eulerEq at h
  rw [h, hjet]
  ring

/-- Count of the three classes of backward pairs equals `C(212,2) = 22366`
(arithmetic identity only; the row classification itself is not checked here). -/
theorem count_identity : 19213 + 2111 + 1042 = Nat.choose 212 2 := by
  rw [Nat.choose_two_right]

end FivefoldJet

-- Scope: Case 1 arithmetic (no jets when all e ≥ -1; Euler equality gives ambient zero).
#print axioms FivefoldJet.case_all_ge
-- Scope: Case 2 arithmetic (all d = -1: everything vanishes).
#print axioms FivefoldJet.case_all_d_neg_one
-- Scope: Case 3 arithmetic (all d = 0, one e = -2: jet sum one, ambient one).
#print axioms FivefoldJet.case_all_d_zero
-- Scope: the count identity only.
#print axioms FivefoldJet.count_identity
