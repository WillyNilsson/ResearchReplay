import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Formalization of the fractional edge packing construction (match) from the
entanglement comparison paper: given nonnegative vertex weights `x : Fin n → ℝ`,
there are symmetric nonnegative pair weights `w i j` (`i ≠ j`) and nonnegative private
weights `p i` with vertex loads `p i + ∑_{j ≠ i} w i j = x i` and total cost
`∑_{i<j} w i j + ∑_i p i = max (max_i x_i) ((∑ x)/2)`. Optimality of this cost over all
feasible weights is also proved.

Construction: circle of circumference `2T`, `T = max(max x, (∑x)/2)`, intervals
`[s_i, s_{i+1}]` (prefix sums) plus a dummy interval `[∑x, 2T]`; `w i j` is the length of
the antipode of interval `i` inside interval `j`, edges to the dummy become private.
-/

namespace QCompareMatching

open Finset

/-- `b(x) = max(max_i x_i, (∑ x_i)/2)`; for `n = 0` the empty supremum is `0` in `ℝ`. -/
noncomputable def bound {n : ℕ} (x : Fin n → ℝ) : ℝ := max (⨆ i, x i) ((∑ i, x i) / 2)

/-- Total cost `∑_{i<j} w_ij + ∑_i p_i`. -/
noncomputable def edgeCost {n : ℕ} (w : Fin n → Fin n → ℝ) (p : Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j ∈ univ.filter (fun j => i < j), w i j) + ∑ i, p i

/-- Feasibility: symmetric, nonnegative off-diagonal pair weights, nonnegative private
weights, and vertex loads `p_i + ∑_{j ≠ i} w_ij = x_i`. -/
def Feasible {n : ℕ} (x : Fin n → ℝ) (w : Fin n → Fin n → ℝ) (p : Fin n → ℝ) : Prop :=
  (∀ i j, w i j = w j i) ∧ (∀ i j, i ≠ j → 0 ≤ w i j) ∧ (∀ i, 0 ≤ p i) ∧
  (∀ i, p i + ∑ j ∈ univ.erase i, w i j = x i)

/-- length of `[a,b] ∩ [c,d]` -/
noncomputable def ovl (a b c d : ℝ) : ℝ := max 0 (min b d - max a c)

/-- clamp form of the overlap -/
noncomputable def clampLen (a b c d : ℝ) : ℝ := max a (min b d) - max a (min b c)

lemma ovl_nonneg (a b c d : ℝ) : 0 ≤ ovl a b c d := le_max_left _ _

lemma ovl_comm (a b c d : ℝ) : ovl a b c d = ovl c d a b := by
  unfold ovl; rw [min_comm b d, max_comm a c]

lemma ovl_shift (a b c d t : ℝ) : ovl (a+t) (b+t) (c+t) (d+t) = ovl a b c d := by
  unfold ovl
  rw [min_add_add_right, max_add_add_right, add_sub_add_right_eq_sub]

lemma clampLen_eq_ovl (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    clampLen a b c d = ovl a b c d := by
  unfold clampLen ovl
  simp only [max_def, min_def]
  split_ifs <;> linarith

lemma tele0 (a b : ℝ) (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ range m, clampLen a b (f k) (f (k+1)) = clampLen a b (f 0) (f m) := by
  induction m with
  | zero => simp [clampLen]
  | succ m ih => rw [sum_range_succ, ih]; unfold clampLen; ring

lemma tele (a b : ℝ) (f : ℕ → ℝ) (c : ℝ) (m : ℕ) :
    ∑ k ∈ range m, clampLen a b (f k + c) (f (k+1) + c) = clampLen a b (f 0 + c) (f m + c) := by
  induction m with
  | zero => simp [clampLen]
  | succ m ih => rw [sum_range_succ, ih]; unfold clampLen; ring

lemma W_symm (T a b c d : ℝ) :
    ovl (a+T) (b+T) c d + ovl (a+T) (b+T) (c+2*T) (d+2*T)
      = ovl (c+T) (d+T) a b + ovl (c+T) (d+T) (a+2*T) (b+2*T) := by
  have k1 := ovl_shift c d (a+T) (b+T) T
  have e1 : a + T + T = a + 2*T := by ring
  have e2 : b + T + T = b + 2*T := by ring
  rw [e1, e2] at k1
  have k2 := ovl_shift a b (c+T) (d+T) T
  have e3 : c + T + T = c + 2*T := by ring
  have e4 : d + T + T = d + 2*T := by ring
  rw [e3, e4] at k2
  rw [k1, k2, ovl_comm a b (c+T) (d+T), ovl_comm c d (a+T) (b+T)]
  ring

lemma iSup_le_of {n : ℕ} (x : Fin n → ℝ) {a : ℝ} (h : ∀ i, x i ≤ a) (ha : 0 ≤ a) :
    (⨆ i, x i) ≤ a := by
  rcases isEmpty_or_nonempty (Fin n) with hE | hN
  · have hr : Set.range x = ∅ := Set.range_eq_empty_iff.mpr hE
    show sSup (Set.range x) ≤ a
    rw [hr, Real.sSup_empty]; exact ha
  · exact ciSup_le h

lemma row_split {n : ℕ} (w : Fin n → Fin n → ℝ) (i : Fin n) :
    ∑ j ∈ univ.erase i, w i j
      = ∑ j, (if i < j then w i j else 0) + ∑ j, (if j < i then w i j else 0) := by
  have ha := add_sum_erase univ (w i) (mem_univ i)
  have hb : ∑ j, w i j = ∑ j, ((if i < j then w i j else 0) + (if j < i then w i j else 0)
      + (if i = j then w i j else 0)) := by
    apply sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with h | h | h
    · rw [if_pos h, if_neg (not_lt.2 h.le), if_neg h.ne]; ring
    · subst h; rw [if_neg (lt_irrefl _), if_pos rfl]; ring
    · rw [if_neg (not_lt.2 h.le), if_pos h, if_neg h.ne']; ring
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq] at hb
  rw [if_pos (mem_univ i)] at hb
  linarith

lemma two_E {n : ℕ} (w : Fin n → Fin n → ℝ) (hs : ∀ i j, w i j = w j i) :
    ∑ i, ∑ j ∈ univ.erase i, w i j = 2 * ∑ i, ∑ j ∈ univ.filter (fun j => i < j), w i j := by
  simp only [sum_filter]
  simp only [row_split w, sum_add_distrib]
  have h2 : ∑ i, ∑ j, (if j < i then w i j else 0) = ∑ i, ∑ j, (if i < j then w i j else 0) := by
    rw [sum_comm]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    rw [hs j i]
  rw [h2]; ring

/-- Scope: optimality — every feasible fractional packing costs at least `b(x)`. -/
theorem cost_ge_bound {n : ℕ} (x : Fin n → ℝ) (w : Fin n → Fin n → ℝ) (p : Fin n → ℝ)
    (hF : Feasible x w p) : bound x ≤ edgeCost w p := by
  unfold Feasible at hF
  obtain ⟨hsym, hw, hp, hload⟩ := hF
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ i, ∑ j ∈ univ.filter (fun j => i < j), w i j := ⟨_, rfl⟩
  have hcost : edgeCost w p = E + ∑ i, p i := by rw [hE]; rfl
  have h2E : ∑ i, ∑ j ∈ univ.erase i, w i j = 2 * E := by rw [hE]; exact two_E w hsym
  have hsumx : ∑ i, x i = ∑ i, p i + ∑ i, ∑ j ∈ univ.erase i, w i j := by
    rw [← sum_add_distrib]; exact sum_congr rfl (fun i _ => (hload i).symm)
  have hpn : 0 ≤ ∑ i, p i := sum_nonneg (fun i _ => hp i)
  have hEn : 0 ≤ E := by
    rw [hE]
    exact sum_nonneg (fun i _ => sum_nonneg (fun j hj => hw i j (ne_of_lt (mem_filter.1 hj).2)))
  have hrow : ∀ k, ∑ j ∈ univ.erase k, w k j ≤ E := by
    intro k
    have ha : (∑ j ∈ univ.erase k, w k j) + ∑ i ∈ univ.erase k, ∑ j ∈ univ.erase i, w i j
        = ∑ i, ∑ j ∈ univ.erase i, w i j :=
      add_sum_erase univ (fun i => ∑ j ∈ univ.erase i, w i j) (mem_univ k)
    have hb : ∑ i ∈ univ.erase k, w i k ≤ ∑ i ∈ univ.erase k, ∑ j ∈ univ.erase i, w i j := by
      apply sum_le_sum; intro i hi
      have hik : i ≠ k := ne_of_mem_erase hi
      exact single_le_sum (f := fun j => w i j) (fun j hj => hw i j (ne_of_mem_erase hj).symm)
        (mem_erase.2 ⟨hik.symm, mem_univ k⟩)
    have hc : ∑ i ∈ univ.erase k, w i k = ∑ j ∈ univ.erase k, w k j :=
      sum_congr rfl (fun i _ => hsym i k)
    linarith
  unfold bound
  rw [hcost]
  apply max_le
  · apply iSup_le_of x
    · intro k
      have h1 := hload k
      have h2 := hrow k
      have h3 := single_le_sum (f := p) (fun i _ => hp i) (mem_univ k)
      linarith
    · linarith
  · linarith

/-- Scope: existence (match) — an explicit circle/antipode construction gives a feasible
packing with zero diagonal whose cost equals `b(x) = max(max_i x_i, (∑ x)/2)`. -/
theorem exists_packing {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ w : Fin n → Fin n → ℝ, ∃ p : Fin n → ℝ,
      Feasible x w p ∧ (∀ i, w i i = 0) ∧ edgeCost w p = bound x := by
  obtain ⟨y, hyx, hy0⟩ : ∃ y : ℕ → ℝ, (∀ k (h : k < n), y k = x ⟨k, h⟩) ∧ ∀ k, 0 ≤ y k := by
    refine ⟨fun k => if h : k < n then x ⟨k, h⟩ else 0, fun k h => dif_pos h, fun k => ?_⟩
    dsimp only
    split_ifs
    · exact hx _
    · exact le_refl 0
  have hxy : ∀ i : Fin n, y i.val = x i := fun i => hyx i.val i.isLt
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℝ, ∀ k, s k = ∑ j ∈ range k, y j := ⟨_, fun k => rfl⟩
  have hs0 : s 0 = 0 := by rw [hs, sum_range_zero]
  have hsucc : ∀ k, s (k+1) = s k + y k := by intro k; rw [hs, hs, sum_range_succ]
  have hsmono : ∀ k, s k ≤ s (k+1) := fun k => by rw [hsucc]; linarith [hy0 k]
  have hsnn : ∀ k, 0 ≤ s k := by intro k; rw [hs]; exact sum_nonneg (fun j _ => hy0 j)
  have hsle : ∀ m d, s m ≤ s (m + d) := by
    intro m d
    induction d with
    | zero => simp
    | succ d ih => rw [← add_assoc, hsucc]; linarith [hy0 (m+d)]
  have hIle : ∀ k, k < n → s (k+1) ≤ s n := by
    intro k hk
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ n from hk)
    have h := hsle (k+1) d
    rw [← hd] at h
    exact h
  have hsum : ∑ i, x i = s n := by
    rw [hs, ← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl (fun i _ => (hxy i).symm)
  have hlen : ∀ i : Fin n, s (i.val+1) - s i.val = x i := fun i => by
    rw [hsucc, ← hxy i]; ring
  obtain ⟨M, hM⟩ : ∃ M, M = ⨆ i, x i := ⟨_, rfl⟩
  have hxM : ∀ i, x i ≤ M := fun i => by
    rw [hM]; exact le_ciSup (Set.finite_range x).bddAbove i
  have hMS : M ≤ s n := by
    rw [hM]
    exact iSup_le_of x (fun i => by
      rw [← hsum]; exact single_le_sum (f := x) (fun j _ => hx j) (mem_univ i)) (hsnn n)
  obtain ⟨T, hT⟩ : ∃ T, T = max M (s n / 2) := ⟨_, rfl⟩
  have hTM : M ≤ T := by rw [hT]; exact le_max_left _ _
  have hTS : s n / 2 ≤ T := by rw [hT]; exact le_max_right _ _
  have hTle : T ≤ s n := by rw [hT]; exact max_le hMS (by linarith [hsnn n])
  have hT0 : 0 ≤ T := by linarith [hsnn n]
  obtain ⟨w, hw⟩ : ∃ w : Fin n → Fin n → ℝ, ∀ i j, w i j =
      ovl (s i.val + T) (s (i.val+1) + T) (s j.val) (s (j.val+1))
      + ovl (s i.val + T) (s (i.val+1) + T) (s j.val + 2*T) (s (j.val+1) + 2*T) :=
    ⟨_, fun i j => rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : Fin n → ℝ, ∀ i, p i =
      ovl (s i.val + T) (s (i.val+1) + T) (s n) (2*T)
      + ovl (s i.val + T) (s (i.val+1) + T) (s n + 2*T) (2*T + 2*T) :=
    ⟨_, fun i => rfl⟩
  have hwnn : ∀ i j, 0 ≤ w i j := fun i j => by
    rw [hw]; exact add_nonneg (ovl_nonneg _ _ _ _) (ovl_nonneg _ _ _ _)
  have hpnn : ∀ i, 0 ≤ p i := fun i => by
    rw [hp]; exact add_nonneg (ovl_nonneg _ _ _ _) (ovl_nonneg _ _ _ _)
  have hdiag : ∀ i, w i i = 0 := by
    intro i
    rw [hw]
    have h1 := hlen i
    have h2 := hxM i
    have h3 := hsmono i.val
    have e1 : ovl (s i.val + T) (s (i.val+1) + T) (s i.val) (s (i.val+1)) = 0 := by
      unfold ovl; simp only [max_def, min_def]; split_ifs <;> linarith
    have e2 : ovl (s i.val + T) (s (i.val+1) + T) (s i.val + 2*T) (s (i.val+1) + 2*T) = 0 := by
      unfold ovl; simp only [max_def, min_def]; split_ifs <;> linarith
    rw [e1, e2, add_zero]
  have hsym : ∀ i j, w i j = w j i := by
    intro i j; rw [hw, hw]; exact W_symm T _ _ _ _
  have hload : ∀ i, p i + ∑ j ∈ univ.erase i, w i j = x i := by
    intro i
    have ha : w i i + ∑ j ∈ univ.erase i, w i j = ∑ j, w i j := add_sum_erase univ (w i) (mem_univ i)
    rw [hdiag] at ha
    have hab : s i.val + T ≤ s (i.val+1) + T := by linarith [hsmono i.val]
    have hA : ∑ j, w i j = ∑ k ∈ range n,
        (clampLen (s i.val + T) (s (i.val+1) + T) (s k) (s (k+1))
        + clampLen (s i.val + T) (s (i.val+1) + T) (s k + 2*T) (s (k+1) + 2*T)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl
      intro j _
      rw [hw, clampLen_eq_ovl (s i.val + T) (s (i.val+1) + T) (s j.val) (s (j.val+1)) hab
          (hsmono j.val),
        clampLen_eq_ovl (s i.val + T) (s (i.val+1) + T) (s j.val + 2*T) (s (j.val+1) + 2*T) hab
          (by linarith [hsmono j.val])]
    rw [sum_add_distrib, tele0, tele0, hs0, zero_add] at hA
    have hP : p i = clampLen (s i.val + T) (s (i.val+1) + T) (s n) (2*T)
        + clampLen (s i.val + T) (s (i.val+1) + T) (s n + 2*T) (2*T + 2*T) := by
      rw [hp, clampLen_eq_ovl (s i.val + T) (s (i.val+1) + T) (s n) (2*T) hab (by linarith),
        clampLen_eq_ovl (s i.val + T) (s (i.val+1) + T) (s n + 2*T) (2*T + 2*T) hab
          (by linarith)]
    have hfin : clampLen (s i.val + T) (s (i.val+1) + T) 0 (s n)
        + clampLen (s i.val + T) (s (i.val+1) + T) (2*T) (s n + 2*T)
        + (clampLen (s i.val + T) (s (i.val+1) + T) (s n) (2*T)
        + clampLen (s i.val + T) (s (i.val+1) + T) (s n + 2*T) (2*T + 2*T))
        = clampLen (s i.val + T) (s (i.val+1) + T) 0 (2*T + 2*T) := by
      unfold clampLen; ring
    have hval : clampLen (s i.val + T) (s (i.val+1) + T) 0 (2*T + 2*T) = x i := by
      rw [← hlen i]
      have h1 := hsnn i.val
      have h2 := hsmono i.val
      have h3 := hIle i.val i.isLt
      unfold clampLen
      simp only [max_def, min_def]
      split_ifs <;> linarith
    linarith [ha, hA, hP, hfin, hval]
  have hPsum : ∑ i, p i = 2*T - s n := by
    have hA : ∑ i, p i = ∑ k ∈ range n,
        (clampLen (s n) (2*T) (s k + T) (s (k+1) + T)
        + clampLen (s n + 2*T) (2*T + 2*T) (s k + T) (s (k+1) + T)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl
      intro j _
      have h2 : s j.val + T ≤ s (j.val+1) + T := by linarith [hsmono j.val]
      rw [hp, ovl_comm (s j.val + T) (s (j.val+1) + T) (s n) (2*T),
        ovl_comm (s j.val + T) (s (j.val+1) + T) (s n + 2*T) (2*T + 2*T),
        clampLen_eq_ovl (s n) (2*T) (s j.val + T) (s (j.val+1) + T) (by linarith) h2,
        clampLen_eq_ovl (s n + 2*T) (2*T + 2*T) (s j.val + T) (s (j.val+1) + T)
          (by linarith) h2]
    rw [sum_add_distrib, tele, tele, hs0, zero_add] at hA
    have h0 := hsnn n
    have v1 : clampLen (s n) (2*T) T (s n + T) = 2*T - s n := by
      unfold clampLen; simp only [max_def, min_def]; split_ifs <;> linarith
    have v2 : clampLen (s n + 2*T) (2*T + 2*T) T (s n + T) = 0 := by
      unfold clampLen; simp only [max_def, min_def]; split_ifs <;> linarith
    linarith [hA, v1, v2]
  have h2E := two_E w hsym
  have hsumx : ∑ i, x i = ∑ i, p i + ∑ i, ∑ j ∈ univ.erase i, w i j := by
    rw [← sum_add_distrib]; exact sum_congr rfl (fun i _ => (hload i).symm)
  refine ⟨w, p, ?_, hdiag, ?_⟩
  · unfold Feasible
    exact ⟨hsym, fun i j _ => hwnn i j, hpnn, hload⟩
  · unfold edgeCost bound
    rw [← hM, hsum, ← hT]
    linarith [h2E, hsumx, hPsum, hsum]

end QCompareMatching

#print axioms QCompareMatching.exists_packing
#print axioms QCompareMatching.cost_ge_bound
