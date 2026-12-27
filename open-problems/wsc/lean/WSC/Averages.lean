import WSC.Weak
import WSC.Oscillation
import WSC.Adaptive

/-!
# Vector averages and separated tails

The weighted vectors have the same weak-star limit as the original
sequence whenever their mass is one. With two independent samples,
the distance is therefore large. A balanced pair from two copies of
the same plan can instead be arbitrarily close.
-/
noncomputable section
open Set Filter NormedSpace Topology
namespace WSC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def avg (x : ℕ → E) : Trace → E
| [] => 0
| (i,w)::a => avg x a + (w : ℝ) • x i

theorem avg_norm {x : ℕ → E} (h : ∀ i, ‖x i‖ ≤ 1) (a : Trace) : ‖avg x a‖ ≤ mass a := by
  induction a with
  | nil => simp [avg,mass]
  | cons p a ih =>
    obtain ⟨i,w⟩ := p
    rw [avg,mass]
    apply (norm_add_le _ _).trans
    apply add_le_add ih
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (NNRat.cast_nonneg w)]
    exact mul_le_of_le_one_right (NNRat.cast_nonneg w) (h i)

theorem eval_avg (x : ℕ → E) (f : StrongDual ℝ E) (a : Trace) :
    f (avg x a) = score (fun i ↦ f (x i)) a := by
  induction a with
  | nil => simp [avg,score]
  | cons p a ih =>
    obtain ⟨i,w⟩ := p
    rw [avg,score,map_add,map_smul,ih,smul_eq_mul]

theorem score_bound {f : ℕ → ℝ} {a : Trace} {c ε : ℝ}
    (h : ∀ p ∈ a, |f p.1 - c| ≤ ε) : |score f a - mass a * c| ≤ mass a * ε := by
  induction a with
  | nil => simp [score,mass]
  | cons p a ih =>
    obtain ⟨i,w⟩ := p
    have hh := ih (fun q hq ↦ h q (List.mem_cons_of_mem _ hq))
    have hi : |f i - c| ≤ ε := h _ List.mem_cons_self
    have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hi).1 (NNRat.cast_nonneg (α := ℝ) w)
    have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hi).2 (NNRat.cast_nonneg (α := ℝ) w)
    rw [abs_le,score,mass]
    constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]

variable {x : ℕ → E} {w : Bidual E} {δ : ℝ} {T : Plan}

theorem Escapes.avg_lim (h : Escapes x w δ) (hm : ∀ᶠ a in T.run [], mass a = 1)
    (f : StrongDual ℝ E) :
    Tendsto (fun a ↦ f (avg x a)) (T.run []) (𝓝 (w f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (h.conv f) (ε/2) (by linarith))
  filter_upwards [hm,T.late N [] (by simp)] with a ha hh
  have hb : ∀ p ∈ a, |f (x p.1) - w f| ≤ ε/2 := by
    intro p hp
    simpa [Real.dist_eq] using (hN p.1 (hh p hp).le).le
  have hd := score_bound (f := fun i ↦ f (x i)) hb
  rw [ha,one_mul,one_mul] at hd
  rw [Real.dist_eq,eval_avg]
  exact hd.trans_lt (by linarith)

theorem Escapes.late_far (h : Escapes x w δ) (hm : ∀ᶠ a in T.run [], mass a = 1)
    (z : E) : ∀ᶠ a in T.run [], δ ≤ dist z (avg x a) := by
  by_contra hn
  have hh := Ultrafilter.eventually_not.mpr hn
  apply (h.away z).not_ge
  apply ContinuousLinearMap.opNorm_le_bound _ h.pos.le
  intro f
  apply le_of_tendsto ((tendsto_const_nhds (x := f z)).sub (h.avg_lim hm f)).norm
  filter_upwards [hh] with a ha
  change ¬δ ≤ dist z (avg x a) at ha
  rw [dist_eq_norm] at ha
  change ‖f z - f (avg x a)‖ ≤ _
  rw [← map_sub, mul_comm δ]
  exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (le_of_not_ge ha) (norm_nonneg _))

def readings (x : ℕ → E) (a : Kalton.Ball E) (i : ℕ) : ℝ := Kalton.ev a (x i)

theorem Escapes.plan (h : Escapes x w δ) {η e : ℝ} (hη : 0 < η) (he : 0 < e) :
    ∃ T : Plan, ∀ᶠ a in T.run [], mass a = 1 ∧
      ∀ p, charge (readings x p) η a ≤ e := by
  have hc : ∀ i, Continuous fun p ↦ readings x p i := fun i ↦ Kalton.continuous_ev (x i)
  have hg := all_good hc (fun p ↦ (h.conv (Kalton.ev p)).cauchySeq) hη
  obtain ⟨P,hP⟩ := hg 1 e he
  refine ⟨P,?_⟩
  filter_upwards [hP] with a ha
  exact ⟨ha.1.trans NNRat.cast_one,fun p ↦ ha.2.2 p trivial⟩

theorem Escapes.close (h : Escapes x w δ) {η e r : ℝ} (hη : 0 < η)
    (hT : ∀ᶠ a in T.run [], mass a = 1 ∧ ∀ p, charge (readings x p) η a ≤ e)
    {D : Kernel} (hd : Commutes D) (hF : Far D r (T.run []) (T.run [])) :
    ∃ a b, mass a = 1 ∧ mass b = 1 ∧ r < D a b ∧ dist (avg x a) (avg x b) ≤ η + 4*e := by
  have hf (p : Kalton.Ball E) (i : ℕ) : |readings x p i| ≤ 1 :=
    (Kalton.ev_le p _).trans (h.unit i)
  have hP : Goal (fun a ↦ True ∧ ∀ p, charge (readings x p) η a ≤ e) T [] :=
    hT.mono fun _ ha ↦ ⟨ha.1,trivial,ha.2⟩
  obtain ⟨a,b,ha,_,hb,_,hr,he⟩ := close_pair hf hd hη hP hF
  refine ⟨a,b,ha,hb,hr,?_⟩
  obtain ⟨p,hp⟩ := Kalton.norming_sub (avg x a) (avg x b)
  rw [dist_eq_norm, ← hp,eval_avg,eval_avg]
  exact (le_abs_self _).trans (he p)

end WSC
