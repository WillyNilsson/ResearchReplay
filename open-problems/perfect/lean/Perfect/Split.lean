import Perfect.Wave

open Set MeasureTheory Filter Topology
noncomputable section

namespace PerfectCopies

theorem two_points {P : Set ℝ} (hP : Preperfect P) (h : P.Nonempty) :
    ∃ a ∈ P, ∃ b ∈ P, a < b := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, ⟨_, hb⟩, hba⟩ :=
    preperfect_iff_nhds.mp hP a ha univ Filter.univ_mem
  rcases lt_or_gt_of_ne hba with h'|h'
  · exact ⟨b,hb,a,ha,h'⟩
  · exact ⟨a,ha,b,hb,h'⟩

private theorem close_images {a b s t d w u v : ℝ} (hab : a < b)
    (ht : t ∈ Icc s (s+d)) (hs : 1 ≤ s) (ht' : t ≤ 3) (_hd : 0 ≤ d)
    (hw : 0 < w) (hwd : 5 * d * (b-a) ≤ w)
    (hu : u ∈ Ioo (a-w/10) (a+w/10)) (hv : v ∈ Ioo (b-w/10) (b+w/10)) :
    s*(b-a)-w < t*(v-u) ∧ t*(v-u) < s*(b-a)+w := by
  have ht0 : 0 ≤ t := le_trans (by linarith) ht.1
  have h₁ := mul_le_mul_of_nonneg_left
    (show b-a-w/5 ≤ v-u by linarith [hv.1,hu.2]) ht0
  have h₂ := mul_le_mul_of_nonneg_left
    (show v-u ≤ b-a+w/5 by linarith [hv.2,hu.1]) ht0
  have h₃ := mul_le_mul_of_nonneg_right ht.1 (sub_nonneg.mpr hab.le)
  have h₄ := mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr hab.le)
  have h₅ := mul_le_mul_of_nonneg_right ht' hw.le
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,hw,hwd]

theorem split (μ : Measure ℝ) [IsFiniteMeasure μ] {P : Set ℝ} (hP : Preperfect P)
    (hp : P.Nonempty) {n : ℕ} (hn : 0 < n) {s d : ℝ} (hs : 1 ≤ s)
    (hs' : s ≤ 2) (hd : 0 ≤ d) (hd' : d ≤ 1/(10*n)) :
    ∃ A B M : Set ℝ, (Preperfect A ∧ A.Nonempty) ∧ (Preperfect B ∧ B.Nonempty) ∧
      IsOpen M ∧ μ.real M ≤ (1+1/(n:ℝ))/2 * μ.real univ ∧
      ∀ H G : Set ℝ, covers A H s d → covers B G s d → covers P (M ∩ (H ∪ G)) s d := by
  obtain ⟨a, ha, b, hb, hab⟩ := two_points hP hp
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hba := sub_pos.mpr hab
  let L := s*(b-a)
  let w := L / (2*n)
  have hL : 0 < L := mul_pos (by linarith) hba
  have hw : 0 < w := by unfold w; positivity
  have hw' : (n:ℝ)*w ≤ L := by
    unfold w
    have hh : 0 < (n:ℝ) := by linarith
    field_simp
    linarith
  obtain ⟨c, hc⟩ := small_wave μ hn hw hw'
  let A := Ioo (a-w/10) (a+w/10) ∩ P
  let B := Ioo (b-w/10) (b+w/10) ∩ P
  let M := wave (2*L) c (L+w)
  refine ⟨A,B,M, ⟨hP.open_inter isOpen_Ioo,a,⟨by linarith, by linarith⟩,ha⟩,
    ⟨hP.open_inter isOpen_Ioo,b,⟨by linarith, by linarith⟩,hb⟩,wave_open _ _ _, hc, ?_⟩
  intro H G hH hG t ht x
  obtain ⟨u, hu, huy⟩ := hH t ht x
  obtain ⟨v, hv, hvy⟩ := hG t ht x
  have hd'' := (le_div_iff₀ (by positivity : 0 < (10:ℝ)*n)).mp hd'
  have ht' : t ≤ 3 := by
    nlinarith [ht.2, mul_le_mul_of_nonneg_left hn' hd]
  have hwd : 5*d*(b-a) ≤ w := by
    unfold w L
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (hd''.trans hs) hba.le]
  have h := close_images hab ht hs ht' hd hw hwd hu.1 hv.1
  have hgap : x+t*u ∈ M ∨ x+t*v ∈ M :=
    wave_gap (by positivity) (by unfold L; linarith [h.1]) (by unfold L; linarith [h.2])
  rcases hgap with hu'|hv'
  · exact ⟨u,hu.2,hu',Or.inl huy⟩
  · exact ⟨v,hv.2,hv',Or.inr hvy⟩

end PerfectCopies
