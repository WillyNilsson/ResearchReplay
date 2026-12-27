import Perfect.Base

open Set MeasureTheory Filter Topology Function
noncomputable section

namespace PerfectCopies

/-- A periodic union of open intervals. -/
def wave (T a w : ℝ) : Set ℝ :=
  {y | ∃ k : ℤ, a + k * T < y ∧ y < a + k * T + w}

theorem wave_open (T a w : ℝ) : IsOpen (wave T a w) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨k, hlo, hhi⟩
  exact Filter.mem_of_superset (Ioo_mem_nhds hlo hhi) (fun _ hx ↦ ⟨k, hx⟩)

theorem wave_gap {T a w y z : ℝ} (hT : 0 < T)
    (lo : T - w < z - y) (hi : z - y < w) :
    y ∈ wave T a w ∨ z ∈ wave T a w := by
  let k := ⌊(y-a-w)/T⌋
  have hh : (k : ℝ) * T ≤ y-a-w := (le_div_iff₀ hT).mp (Int.floor_le _)
  have ht : y-a-w < ((k : ℝ)+1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one _)
  by_cases h : a + ((k : ℝ)+1) * T < y
  · left
    refine ⟨k+1, ?_⟩
    push_cast
    constructor <;> linarith
  · right
    refine ⟨k+1, ?_⟩
    push_cast
    constructor <;> linarith

theorem wave_overlap {L a w : ℝ} (hL : 0 ≤ L) :
    wave (2*L) a (L+w) ∩ wave (2*L) (a+L) (L+w) ⊆ wave L a w := by
  rintro y ⟨⟨k, h₁, h₂⟩, ⟨l, h₃, h₄⟩⟩
  rcases le_or_gt k l with hk|hk
  · have hm := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ l by exact_mod_cast hk) hL
    refine ⟨2*k+1, ?_⟩
    push_cast
    constructor <;> linarith
  · have hl : (l : ℝ) + 1 ≤ k := by exact_mod_cast (show l+1 ≤ k by omega)
    have hm := mul_le_mul_of_nonneg_right hl hL
    refine ⟨2*k, ?_⟩
    push_cast
    constructor <;> linarith

theorem wave_disjoint {T a b w : ℝ} (hT : 0 ≤ T)
    (h : a+w ≤ b) (h' : b+w ≤ a+T) :
    Disjoint (wave T a w) (wave T b w) := by
  rw [Set.disjoint_left]
  rintro y ⟨k, h₁, h₂⟩ ⟨l, h₃, h₄⟩
  rcases le_or_gt k l with hk|hk
  · have hm := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ l by exact_mod_cast hk) hT
    linarith
  · have hl : (l : ℝ) + 1 ≤ k := by exact_mod_cast (show l+1 ≤ k by omega)
    have hm := mul_le_mul_of_nonneg_right hl hT
    linarith

theorem wave_sum (μ : Measure ℝ) [IsFiniteMeasure μ] {n : ℕ} {a T w : ℝ}
    (hw : 0 < w) (hT : n*w ≤ T) :
    ∑ j : Fin n, μ.real (wave T (a + j.val*w) w) ≤ μ.real univ := by
  let f (j : Fin n) := wave T (a + j.val*w) w
  have hdis : ∀ i j : Fin n, i < j → Disjoint (f i) (f j) := by
    intro i j hij
    apply wave_disjoint (le_trans (by positivity) hT)
    · have h : (i.val : ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
      linarith [mul_le_mul_of_nonneg_right h hw.le]
    · have h : (j.val : ℝ)+1 ≤ n := by exact_mod_cast (show j.val+1 ≤ n from j.isLt)
      linarith [mul_le_mul_of_nonneg_right h hw.le, mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hw.le]
  have hpair : Pairwise (Disjoint on f) := by
    intro i j h
    rcases lt_or_gt_of_ne h with h'|h'
    · exact hdis i j h'
    · exact (hdis j i h').symm
  rw [← measureReal_iUnion_fintype (μ := μ) hpair (fun i ↦ (wave_open _ _ _).measurableSet)]
  exact measureReal_mono (subset_univ _)

theorem fin_mean {n : ℕ} (hn : 0 < n) {f : Fin n → ℝ} {a : ℝ}
    (h : ∑ j, f j ≤ a) : ∃ j, f j ≤ a/n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h' : ∑ j, f j ≤ ∑ _j : Fin n, a/n := by
    simpa [nsmul_eq_mul, mul_div_cancel₀ _ hn'.ne'] using h
  obtain ⟨j, _, hj⟩ :=
    Finset.exists_le_of_sum_le (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) h'
  exact ⟨j, hj⟩

theorem small_wave (μ : Measure ℝ) [IsFiniteMeasure μ] {n : ℕ} {L w : ℝ}
    (hn : 0 < n) (hw : 0 < w) (hL : (n : ℝ)*w ≤ L) :
    ∃ a : ℝ, μ.real (wave (2*L) a (L+w)) ≤ (1+1/(n:ℝ))/2 * μ.real univ := by
  obtain ⟨j, hj⟩ := fin_mean hn (wave_sum μ (a := 0) hw hL)
  let a : ℝ := 0 + j.val*w
  let f (b : ℝ) := wave (2*L) b (L+w)
  have ho : μ.real (f a ∩ f (a+L)) ≤ μ.real univ/n :=
    le_trans (measureReal_mono (wave_overlap (le_trans (by positivity) hL))) hj
  have hu : μ.real (f a ∪ f (a+L)) ≤ μ.real univ := measureReal_mono (subset_univ _)
  have he := measureReal_union_add_inter (μ := μ) (s := f a) (t := f (a+L))
    (wave_open _ _ _).measurableSet
  by_cases h : μ.real (f a) ≤ μ.real (f (a+L))
  · use a
    change μ.real (f a) ≤ _
    simp only [div_eq_mul_inv] at *
    linarith
  · use a+L
    change μ.real (f (a+L)) ≤ _
    simp only [div_eq_mul_inv] at *
    linarith

end PerfectCopies
