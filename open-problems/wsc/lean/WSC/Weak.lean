import Kalton.Basic
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# A weak Cauchy sequence escaping the space

We use Banach-Steinhaus to bound a weak Cauchy sequence, and
Banach-Alaoglu to obtain its scalar limit as an element of the bidual.
-/
noncomputable section
open Set Filter NormedSpace Topology
namespace WSC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def WeakCauchy (x : ℕ → E) : Prop :=
  ∀ f : StrongDual ℝ E, CauchySeq (fun n ↦ f (x n))

def WeakLimit (x : ℕ → E) (z : E) : Prop :=
  ∀ f : StrongDual ℝ E, Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f z))

def SequentiallyComplete (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ x : ℕ → E, WeakCauchy x → ∃ z, WeakLimit x z

theorem bounded {x : ℕ → E} (h : WeakCauchy x) :
    ∃ B : ℝ, 0 < B ∧ ∀ n, ‖x n‖ ≤ B := by
  let J := inclusionInDoubleDual ℝ E
  have hc (f : StrongDual ℝ E) : ∃ C, ∀ n, ‖J (x n) f‖ ≤ C := by
    obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete (h f)
    obtain ⟨C,hC⟩ := ha.norm.bddAbove_range
    exact ⟨C,fun n ↦ hC ⟨n,rfl⟩⟩
  obtain ⟨B,hB⟩ := banach_steinhaus (g := fun n ↦ J (x n)) hc
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun n ↦ ?_⟩
  rw [← (inclusionInDoubleDualLi (E := E) ℝ).norm_map (x n)]
  exact (hB n).trans (le_max_right _ _)

theorem unit_failure (h : ¬SequentiallyComplete E) :
    ∃ x : ℕ → E, (∀ n, ‖x n‖ ≤ 1) ∧ WeakCauchy x ∧ ¬∃ z, WeakLimit x z := by
  unfold SequentiallyComplete at h
  obtain ⟨x,hx⟩ := not_forall.mp h
  have hc : WeakCauchy x := Classical.byContradiction fun hn ↦ hx fun hh ↦ (hn hh).elim
  obtain ⟨B,hB,hb⟩ := bounded hc
  let y (n : ℕ) := B⁻¹ • x n
  refine ⟨y,?_,?_,?_⟩
  · intro n
    unfold y
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hB)]
    exact (mul_le_mul_of_nonneg_left (hb n) (inv_pos.mpr hB).le).trans (inv_mul_cancel₀ hB.ne').le
  · intro f
    obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete (hc f)
    simpa only [y,map_smul] using (ha.const_smul B⁻¹).cauchySeq
  · rintro ⟨z,hz⟩
    refine hx fun _ ↦ ⟨B • z,fun f ↦ ?_⟩
    simpa only [y,map_smul,smul_inv_smul₀ hB.ne'] using (hz f).const_smul B

abbrev Bidual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  StrongDual ℝ (StrongDual ℝ E)

structure Escapes (x : ℕ → E) (w : Bidual E) (δ : ℝ) : Prop where
  unit (n : ℕ) : ‖x n‖ ≤ 1
  conv (f : StrongDual ℝ E) : Tendsto (fun n ↦ f (x n)) atTop (𝓝 (w f))
  pos : 0 < δ
  away (z : E) : δ < ‖inclusionInDoubleDual ℝ E z - w‖

theorem escaping [CompleteSpace E] (h : ¬SequentiallyComplete E) :
    ∃ x : ℕ → E, ∃ w δ, Escapes x w δ := by
  obtain ⟨x,hx,hc,hn⟩ := unit_failure h
  let V := Ultrafilter.of (atTop : Filter ℕ)
  let J := inclusionInDoubleDual ℝ E
  obtain ⟨w, hw⟩ := Kalton.dual_lim (fun n ↦ J (x n)) 1
    (fun n ↦ (double_dual_bound ℝ E (x n)).trans (hx n)) V
  have ht (f : StrongDual ℝ E) : Tendsto (fun n ↦ f (x n)) atTop (𝓝 (w f)) := by
    obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete (hc f)
    have he : a = w f := tendsto_nhds_unique (ha.mono_left (Ultrafilter.of_le _)) (hw f)
    exact he ▸ ha
  have hn' : w ∈ (range J)ᶜ := by
    rintro ⟨z,rfl⟩
    exact hn ⟨z,ht⟩
  have hi : Isometry J := (inclusionInDoubleDualLi (E := E) ℝ).isometry
  have he : IsClosedEmbedding J := hi.isClosedEmbedding
  have hclosed : IsClosed (range J) := he.isClosed_range
  obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl w hn'
  refine ⟨x,w,d/2,hx,ht,by linarith,fun z ↦ ?_⟩
  have hu : d ≤ dist (J z) w := le_of_not_gt fun hh ↦ hball (Metric.mem_ball.mpr hh) ⟨z,rfl⟩
  change d ≤ ‖J z - w‖ at hu
  exact lt_of_lt_of_le (by linarith : d/2 < d) hu

end WSC
