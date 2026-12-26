import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Countable convex combinations of balanced signs

The hypotheses and conclusions hold pointwise, including on null sets.
We first isolate the existence of a single admissible split. Given this
local input, the residual mass vanishes for any sequence of splits
attaining at least half the supremum of admissible step sizes.
-/

noncomputable section
namespace SignBalance
open MeasureTheory Filter Topology Set

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A balanced member of the pointwise unit ball. -/
def Balanced (μ : Measure X) (f : X → ℝ) : Prop :=
  Measurable f ∧ (∫ x, f x ∂μ) = 0 ∧ ∀ x, |f x| ≤ 1

/-- A measurable balanced sign. -/
def Sign (μ : Measure X) (b : X → ℝ) : Prop :=
  Balanced μ b ∧ ∀ x, b x = 1 ∨ b x = -1

/-- Admissible sizes for the first term of a convex combination. -/
def Sizes (μ : Measure X) (f : X → ℝ) : Set ℝ :=
  {t | 0 < t ∧ t ≤ 1/4 ∧ ∃ b, Sign μ b ∧ ∀ x, |f x - t * b x| ≤ 1 - t}

/-- A sign working at the limit still works with half the weight nearby. -/
theorem half_size {f v : X → ℝ} {t : ℝ} (hf : Balanced μ f)
    (ht : t ∈ Sizes μ v) (hclose : ∀ x, |f x - v x| ≤ t) :
    t / 2 ∈ Sizes μ f := by
  obtain ⟨hp, ht, b, hb, hv⟩ := ht
  refine ⟨by linarith, by linarith, b, hb, fun x => ?_⟩
  have hx := abs_le.mp (hf.2.2 x)
  have hy := abs_le.mp (hclose x)
  have hz := abs_le.mp (hv x)
  rcases hb.2 x with h | h <;> rw [h] at hz ⊢ <;>
    rw [abs_le] <;> constructor <;> linarith

section Finite

variable [IsFiniteMeasure μ]

private theorem integrable {f : X → ℝ} (hf : Balanced μ f) : Integrable f μ :=
  Integrable.of_bound hf.1.aestronglyMeasurable 1
    (.of_forall fun x => by simpa only [Real.norm_eq_abs] using hf.2.2 x)

private theorem next {f : X → ℝ} (hf : Balanced μ f) (hn : (Sizes μ f).Nonempty) :
    ∃ (t : ℝ) (b : X → ℝ) (u : {v : X → ℝ // Balanced μ v}),
      0 < t ∧ t ≤ 1 / 4 ∧ Sign μ b ∧ (∀ r ∈ Sizes μ f, r ≤ 2 * t) ∧
        ∀ x, f x = t * b x + (1 - t) * u.val x := by
  have hbdd : BddAbove (Sizes μ f) := ⟨1/4, fun _ hr => hr.2.1⟩
  have hsup : 0 < sSup (Sizes μ f) := by
    obtain ⟨r, hr⟩ := hn
    exact lt_of_lt_of_le hr.1 (le_csSup hbdd hr)
  obtain ⟨t, ⟨hp, ht, b, hb, hv⟩, hg⟩ :=
    exists_lt_of_lt_csSup hn (show sSup (Sizes μ f)/2 < sSup (Sizes μ f) by linarith)
  have hd : 0 < 1 - t := by linarith
  let u := fun x => (f x - t * b x) / (1 - t)
  have hu : Balanced μ u := by
    refine ⟨(hf.1.sub (hb.1.1.const_mul t)).div_const _, ?_, fun x => ?_⟩
    · dsimp [u]
      rw [integral_div, integral_sub (integrable hf) ((integrable hb.1).const_mul t),
        integral_const_mul, hf.2.1, hb.1.2.1]
      simp
    · dsimp [u]
      rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, one_mul]
      exact hv x
  refine ⟨t, b, ⟨u, hu⟩, hp, ht, hb, fun r hr => ?_, fun x => ?_⟩
  · linarith [le_csSup hbdd hr]
  · dsimp [u]
    rw [mul_div_cancel₀ _ hd.ne']
    ring

private theorem closed {f : ℕ → X → ℝ} {v : X → ℝ} (hf : ∀ n, Balanced μ (f n))
    (hv : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (v x))) : Balanced μ v := by
  refine ⟨measurable_of_tendsto_metrizable (fun n => (hf n).1) (tendsto_pi_nhds.mpr hv),
    ?_, fun x => le_of_tendsto (hv x).abs (.of_forall fun n => (hf n).2.2 x)⟩
  have hi := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ))
    (fun n => (hf n).1.aestronglyMeasurable) (integrable_const 1)
    (fun n => .of_forall fun x => by simpa only [Real.norm_eq_abs] using (hf n).2.2 x)
    (.of_forall hv)
  exact tendsto_nhds_unique hi
    (tendsto_const_nhds.congr fun n => (hf n).2.1.symm)

/-- The sequence R of remaining convex masses tends to zero.
The choice inequality compares to *all* admissible splits, so in particular
it holds for the largest admissible dyadic step. -/
theorem residual_mass
    (hs : ∀ v, Balanced μ v → (Sizes μ v).Nonempty)
    {f b : ℕ → X → ℝ} {t R : ℕ → ℝ}
    (hf : ∀ n, Balanced μ (f n)) (hb : ∀ n, Sign μ (b n))
    (hopt : ∀ n r, r ∈ Sizes μ (f n) → r ≤ 2 * t n)
    (hstep : ∀ n x, f n x = t n * b n x + (1 - t n) * f (n+1) x)
    (hr : ∀ n, R (n+1) = R n * (1 - t n))
    (hpos : ∀ n, 0 ≤ R n) (ha : Antitone R) :
    Tendsto R atTop (𝓝 0) := by
  let L := ⨅ n, R n
  have hL : 0 ≤ L := le_ciInf hpos
  have hlo : BddBelow (range R) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hpos n⟩
  have hle (n) : L ≤ R n := ciInf_le hlo n
  have hlim : Tendsto R atTop (𝓝 L) := tendsto_atTop_ciInf ha hlo
  suffices L = 0 by rwa [this] at hlim
  by_contra hne
  have hl : 0 < L := lt_of_le_of_ne hL (Ne.symm hne)
  have tail (x : X) (n m : ℕ) (hnm : n ≤ m) :
      |R n * f n x - R m * f m x| ≤ R n - R m := by
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have he : R m * f m x - R (m+1) * f (m+1) x = (R m - R (m+1)) * b m x := by
        rw [hstep m x, hr m]
        ring
      have hh := abs_sub_le (R n * f n x) (R m * f m x) (R (m+1) * f (m+1) x)
      have hd : 0 ≤ R m - R (m+1) := sub_nonneg.mpr (ha (Nat.le_succ m))
      rw [he, abs_mul, abs_of_nonneg hd] at hh
      linarith [mul_le_mul_of_nonneg_left ((hb m).1.2.2 x) hd]
  have estimate (x : X) (n m : ℕ) (hnm : n ≤ m) :
      |f m x - f n x| * L ≤ 2 * (R n - L) := by
    have hd : 0 ≤ R n - R m := sub_nonneg.mpr (ha hnm)
    have h := abs_sub_le (R n * f n x) (R m * f m x) (R n * f m x)
    rw [← mul_sub, abs_mul, abs_of_nonneg (hpos n), ← sub_mul, abs_mul,
      abs_of_nonpos (sub_nonpos.mpr (ha hnm))] at h
    rw [abs_sub_comm, mul_comm]
    linarith [mul_le_mul_of_nonneg_right (hle n) (abs_nonneg (f n x - f m x)),
      tail x n m hnm, mul_le_mul_of_nonneg_left ((hf m).2.2 x) hd, hle m]
  have small (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, 2 * (R n - L) < ε * L := by
    have hs' := hlim.eventually (gt_mem_nhds (show L < L + ε * L / 2 by
      linarith [mul_pos he hl]))
    exact hs'.mono fun n hn => by linarith
  have conv (x : X) : ∃ v : ℝ, Tendsto (fun n => f n x) atTop (𝓝 v) := by
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff']
    intro ε he
    obtain ⟨n, hn⟩ := (small ε he).exists
    refine ⟨n, fun m hm => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_mul_lt_mul_right (lt_of_le_of_lt (estimate x n m hm) hn) hL
  choose v hv using conv
  obtain ⟨r, hr'⟩ := hs v (closed hf hv)
  have hnear : ∀ᶠ n in atTop, r / 2 ≤ 2 * t n := by
    filter_upwards [small r hr'.1] with n hn
    apply hopt n
    apply half_size (hf n) hr'
    intro x
    have hx : |v x - f n x| * L ≤ 2 * (R n - L) :=
      le_of_tendsto (((hv x).sub_const (f n x)).abs.mul_const L)
        ((eventually_ge_atTop n).mono fun m hm => estimate x n m hm)
    rw [abs_sub_comm]
    exact le_of_lt (lt_of_mul_lt_mul_right (lt_of_le_of_lt hx hn) hL)
  obtain ⟨n, hn, hn'⟩ := (hnear.and (small (r/2) (by linarith [hr'.1]))).exists
  have hlow := hle (n+1)
  rw [hr] at hlow
  linarith [mul_le_mul_of_nonneg_right hn (hpos n),
    mul_le_mul_of_nonneg_left (hle n) hr'.1.le]

/-- Countable convex decomposition from the existence of one admissible
split at each point of the balanced unit ball. The common partial-sum
error bounds R n tend to zero uniformly in x. -/
theorem convexSigns_of_split
    (hs : ∀ v, Balanced μ v → (Sizes μ v).Nonempty)
    {v : X → ℝ} (hv : Balanced μ v) :
    ∃ (a : ℕ → ℝ) (b : ℕ → X → ℝ) (R : ℕ → ℝ),
      (∀ n, 0 ≤ a n) ∧ HasSum a 1 ∧ (∀ n, Sign μ (b n)) ∧
      (∀ x, HasSum (fun n => a n * b n x) (v x)) ∧
      Tendsto R atTop (𝓝 0) ∧
      ∀ n x, |v x - ∑ i ∈ Finset.range n, a i * b i x| ≤ R n := by
  choose size sign advance prop using
    (fun w : {f : X → ℝ // Balanced μ f} => next w.2 (hs w.1 w.2))
  let path : ℕ → {f : X → ℝ // Balanced μ f} := Nat.rec ⟨v, hv⟩ (fun _ w => advance w)
  let f := fun n => (path n).val
  let t := fun n => size (path n)
  let b := fun n => sign (path n)
  let R : ℕ → ℝ := Nat.rec 1 (fun n r => r * (1 - t n))
  let a := fun n => R n - R (n+1)
  have hf (n) : Balanced μ (f n) := (path n).2
  have hb (n) : Sign μ (b n) := (prop (path n)).2.2.1
  have hs' (n) (x) : f n x = t n * b n x + (1 - t n) * f (n+1) x :=
    (prop (path n)).2.2.2.2 x
  have hr (n) : R (n+1) = R n * (1 - t n) := rfl
  have h0 : R 0 = 1 := rfl
  have hp (n) : 0 ≤ R n := by
    induction n with
    | zero => rw [h0]; exact zero_le_one
    | succ n ih =>
      rw [hr]
      exact mul_nonneg ih (by dsimp [t]; linarith [(prop (path n)).2.1])
  have ha : Antitone R := by
    apply antitone_nat_of_succ_le
    intro n
    rw [hr]
    exact mul_le_of_le_one_right (hp n) (by dsimp [t]; linarith [(prop (path n)).1])
  have hlim := residual_mass hs hf hb (fun n => (prop (path n)).2.2.2.1) hs' hr hp ha
  have hn (n) : 0 ≤ a n := sub_nonneg.mpr (ha (Nat.le_succ n))
  have hm : HasSum a 1 := by
    apply (hasSum_iff_tendsto_nat_of_nonneg hn 1).2
    have hsum (n) : ∑ i ∈ Finset.range n, a i = 1 - R n := by
      induction n with
      | zero => simp [h0]
      | succ n ih => rw [Finset.sum_range_succ, ih]; dsimp [a]; ring
    simp_rw [hsum]
    simpa using hlim.const_sub 1
  have herr (n x) : |v x - ∑ i ∈ Finset.range n, a i * b i x| ≤ R n := by
    have he : v x - ∑ i ∈ Finset.range n, a i * b i x = R n * f n x := by
      induction n with
      | zero =>
        rw [Finset.sum_range_zero, sub_zero, h0, one_mul]
        rfl
      | succ n ih =>
        rw [Finset.sum_range_succ, ← sub_sub, ih, hs' n x]
        dsimp only [a]
        rw [hr]
        ring
    rw [he, abs_mul, abs_of_nonneg (hp n)]
    exact mul_le_of_le_one_right (hp n) ((hf n).2.2 x)
  refine ⟨a, b, R, hn, hm, hb, fun x => ?_, hlim, herr⟩
  have hsum : Summable (fun n => a n * b n x) := by
    apply Summable.of_norm_bounded hm.summable
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn n)]
    exact mul_le_of_le_one_right (hn n) ((hb n).1.2.2 x)
  rw [hsum.hasSum_iff_tendsto_nat, Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hlim.eventually (gt_mem_nhds he)] with n hn'
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (herr n x) hn'

end Finite

section Probability

variable [IsProbabilityMeasure μ]

private def spin (E : Set X) (x : X) : ℝ := 2 * E.indicator (fun _ => (1 : ℝ)) x - 1

omit [MeasurableSpace X] in
private theorem spin_pos {E : Set X} {x : X} (hx : x ∈ E) : spin E x = 1 := by
  simp only [spin, indicator_of_mem hx]
  ring

omit [MeasurableSpace X] in
private theorem spin_neg {E : Set X} {x : X} (hx : x ∉ E) : spin E x = -1 := by
  simp [spin, indicator_of_notMem hx]

private theorem spin_integral {E : Set X} (hE : MeasurableSet E) :
    Integrable (spin E) μ ∧ (∫ x, spin E x ∂μ) = 2 * μ.real E - 1 := by
  have ha := ((integrable_const (μ := μ) (1 : ℝ)).indicator hE).const_mul (2 : ℝ)
  refine ⟨ha.sub (integrable_const 1), ?_⟩
  simp only [spin]
  rw [integral_sub ha (integrable_const 1), integral_const_mul,
    integral_indicator_const _ hE, integral_const, probReal_univ]
  simp

/-- Some strict upper tail below 1 has probability at most one half.
At the delicate boundary where the extremal level itself has probability
one half, balance implies that the function equals a sign almost everywhere. -/
theorem upper_tail {f : X → ℝ} (hf : Balanced μ f) :
    ∃ c : ℝ, c < 1 ∧ μ.real {x | c < f x} ≤ 1 / 2 := by
  by_contra! h
  let c := fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)
  let A := fun n => {x | c n < f x}
  have hA (n) : MeasurableSet (A n) := measurableSet_lt measurable_const hf.1
  have hanti : Antitone A := by
    intro n m hnm x hx
    apply lt_of_le_of_lt (b := c m) _ hx
    dsimp [c]
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast add_le_add_left hnm 1)) _
  let E := ⋂ n, A n
  have hE : MeasurableSet E := MeasurableSet.iInter hA
  have hm : 1 / 2 ≤ μ.real E := by
    have hc := tendsto_measure_iInter_atTop (μ := μ)
      (fun n => (hA n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    have ht : Tendsto (fun n => μ.real (A n)) atTop (𝓝 (μ.real E)) :=
      (ENNReal.tendsto_toReal (measure_ne_top μ E)).comp hc
    exact ge_of_tendsto ht (.of_forall fun n => (h (c n) (by
      dsimp [c]
      exact sub_lt_self _ (by positivity))).le)
  have he : spin E ≤ f := by
    intro x
    by_cases hx : x ∈ E
    · rw [spin_pos hx]
      have hc : Tendsto c atTop (𝓝 1) := by
        simpa [c] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
      exact le_of_tendsto hc (.of_forall fun n => le_of_lt (mem_iInter.mp hx n))
    · rw [spin_neg hx]
      exact (abs_le.mp (hf.2.2 x)).1
  obtain ⟨hi, hI⟩ := spin_integral (μ := μ) hE
  have hmono := integral_mono hi (integrable hf) he
  rw [hI, hf.2.1] at hmono
  have hz : (∫ x, f x - spin E x ∂μ) = 0 := by
    rw [integral_sub (integrable hf) hi, hf.2.1, hI]
    linarith
  have hae : (fun x => f x - spin E x) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => sub_nonneg.mpr (he x))
      ((integrable hf).sub hi)).mp hz
  have hcong : μ.real {x | 0 < f x} = μ.real E := by
    apply measureReal_congr
    filter_upwards [hae] with x hx
    change f x - spin E x = 0 at hx
    change (0 < f x) = (x ∈ E)
    rw [sub_eq_zero.mp hx]
    by_cases hx' : x ∈ E
    · simp [spin_pos hx', hx']
    · simp [spin_neg hx', hx']
  linarith [h 0 zero_lt_one]

/-- Each measurable set can be cut at every intermediate measure. -/
def Cuts (μ : Measure X) : Prop :=
  ∀ C, MeasurableSet C → ∀ r : ℝ, 0 ≤ r → r ≤ μ.real C →
    ∃ E, MeasurableSet E ∧ E ⊆ C ∧ μ.real E = r

private theorem bisect (hc : Cuts μ) {A B : Set X}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : A ⊆ Bᶜ)
    (ha : μ.real A ≤ 1 / 2) (hb : μ.real B ≤ 1 / 2) :
    ∃ E, MeasurableSet E ∧ μ.real E = 1 / 2 ∧ A ⊆ E ∧ E ⊆ Bᶜ := by
  obtain ⟨D, hm, hs, hv⟩ := hc (Bᶜ \ A) (hB.compl.diff hA) (1/2 - μ.real A)
    (sub_nonneg.mpr ha) (by
      rw [measureReal_diff hd hA, measureReal_compl hB, probReal_univ]
      linarith)
  refine ⟨A ∪ D, hA.union hm, ?_, subset_union_left, union_subset hd
    (hs.trans diff_subset)⟩
  have hd' : Disjoint A D := disjoint_left.mpr fun _ h h' => (hs h').2 h
  rw [measureReal_union hd' hm, hv]
  ring

/-- A single pointwise split, including at the endpoints of both tails. -/
theorem split_once (hc : Cuts μ) (f : X → ℝ) (hf : Balanced μ f) :
    (Sizes μ f).Nonempty := by
  have hneg : Balanced μ (fun x => -f x) := by
    refine ⟨hf.1.neg, ?_, fun x => ?_⟩
    · rw [integral_neg, hf.2.1, neg_zero]
    · rw [abs_neg]; exact hf.2.2 x
  obtain ⟨c, hc', hcA⟩ := upper_tail hf
  obtain ⟨d, hd', hdB⟩ := upper_tail hneg
  let t := min (1/4) (min ((1-c)/2) ((1-d)/2))
  have ht : 0 < t := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hq : t ≤ 1 / 4 := min_le_left _ _
  have hca : c ≤ 1 - 2 * t := by
    have hu : t ≤ (1-c)/2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hdb : d ≤ 1 - 2 * t := by
    have hu : t ≤ (1-d)/2 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let A := {x | 1 - 2 * t < f x}
  let B := {x | 1 - 2 * t < -f x}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hf.1
  have hB : MeasurableSet B := measurableSet_lt measurable_const hneg.1
  have hd : A ⊆ Bᶜ := by
    intro x hx hy
    change 1 - 2 * t < f x at hx
    change 1 - 2 * t < -f x at hy
    linarith
  obtain ⟨E, hE, hmass, hleft, hright⟩ := bisect hc hA hB hd
    ((measureReal_mono (fun _ hx => lt_of_le_of_lt hca hx)).trans hcA)
    ((measureReal_mono (fun _ hx => lt_of_le_of_lt hdb hx)).trans hdB)
  have he (x) : spin E x = 1 ∨ spin E x = -1 := by
    by_cases hx : x ∈ E
    · exact .inl (spin_pos hx)
    · exact .inr (spin_neg hx)
  have hs : Sign μ (spin E) := by
    refine ⟨⟨((measurable_const.indicator hE).const_mul 2).sub measurable_const,
      ?_, fun x => ?_⟩, he⟩
    · rw [(spin_integral hE).2, hmass]
      ring
    · rcases he x with hx | hx <;> simp [hx]
  refine ⟨t, ht, hq, spin E, hs, fun x => ?_⟩
  have hfx := abs_le.mp (hf.2.2 x)
  by_cases hx : x ∈ E
  · have hb : -f x ≤ 1 - 2 * t := le_of_not_gt (hright hx)
    rw [spin_pos hx, abs_le]
    constructor <;> linarith
  · have ha : f x ≤ 1 - 2 * t := le_of_not_gt fun h => hx (hleft h)
    rw [spin_neg hx, abs_le]
    constructor <;> linarith

/-- On any probability space admitting cuts of arbitrary size, every
balanced measurable unit function is an exact countable convex combination
of measurable balanced signs, with uniform convergence on every point. -/
theorem convexSigns (hc : Cuts μ) {f : X → ℝ} (hf : Balanced μ f) :
    ∃ (a : ℕ → ℝ) (b : ℕ → X → ℝ) (R : ℕ → ℝ),
      (∀ n, 0 ≤ a n) ∧ HasSum a 1 ∧ (∀ n, Sign μ (b n)) ∧
      (∀ x, HasSum (fun n => a n * b n x) (f x)) ∧
      Tendsto R atTop (𝓝 0) ∧
      ∀ n x, |f x - ∑ i ∈ Finset.range n, a i * b i x| ≤ R n :=
  convexSigns_of_split (split_once hc) hf

end Probability

/-- In particular, cutting by a coordinate with null level sets suffices.
No completeness of the measurable space is needed. -/
theorem cuts_of_coordinate [IsFiniteMeasure μ] {p : X → ℝ} (hp : Measurable p)
    (hbound : ∀ x, p x ∈ Ico (0 : ℝ) 1) (hnull : ∀ r, μ {x | p x = r} = 0) :
    Cuts μ := by
  intro C hC r hr hr'
  let A (t : ℝ) := C ∩ {x | p x < t}
  let F (t : ℝ) := (A t).indicator (fun _ => (1 : ℝ))
  have hA (t) : MeasurableSet (A t) := hC.inter (measurableSet_lt hp measurable_const)
  have he (t) : (∫ x, F t x ∂μ) = μ.real (A t) := by
    dsimp only [F]
    rw [integral_indicator_const _ (hA t)]
    simp
  have hc : Continuous (fun t => ∫ x, F t x ∂μ) := by
    apply continuous_iff_continuousAt.2
    intro t
    apply tendsto_integral_filter_of_dominated_convergence (F := F)
      (f := F t) (fun _ => (1 : ℝ))
    · exact .of_forall fun s => (measurable_const.indicator (hA s)).aestronglyMeasurable
    · refine .of_forall fun s => .of_forall fun x => ?_
      by_cases hx : x ∈ A s <;> simp [F, hx]
    · exact integrable_const _
    · have hne : ∀ᵐ x ∂μ, p x ≠ t := by simpa [ae_iff] using hnull t
      filter_upwards [hne] with x hx
      apply tendsto_const_nhds.congr'
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · filter_upwards [lt_mem_nhds hlt] with s hs
        by_cases hxC : x ∈ C <;> simp [F, A, hxC, hlt, show p x < s from hs]
      · filter_upwards [gt_mem_nhds hgt] with s hs
        simp [F, A, not_lt.mpr hgt.le, not_lt.mpr (le_of_lt (show s < p x from hs))]
  have hzero : A 0 = ∅ := by
    ext x
    simp [A, not_lt.mpr (hbound x).1]
  have hone : A 1 = C := by
    ext x
    simp [A, (hbound x).2]
  obtain ⟨t, _, hv⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show r ∈ Icc (∫ x, F 0 x ∂μ) (∫ x, F 1 x ∂μ) by
      rw [he, he, hzero, hone, measureReal_empty]
      exact ⟨hr, hr'⟩)
  exact ⟨A t, hA t, inter_subset_left, (he t).symm.trans hv⟩

end SignBalance
