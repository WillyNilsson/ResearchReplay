import Kalton.Cells

/-!
# Two approximation properties of the dual covers

At level n the representatives approximate the first n evaluations. They
also inherit membership in the first finitely many closed dual balls.
The latter condition yields norm convergence at each fixed functional.
-/
noncomputable section
open Set Topology Filter Metric TopologicalSpace

namespace Kalton
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

structure System where
  level : ℕ → Level (Ball E)
  refines : ∀ a b, a ≤ b → Level.Refines (level a) (level b)
  weak : ∀ (x : E) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
    ∀ c ∈ (level n).cells, ∀ f ∈ c.carrier, |ev f x - ev c.point x| ≤ ε
  strong : ∀ (f : Ball E) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop,
    ∀ c ∈ (level n).cells, f ∈ c.carrier → ‖ev f - ev c.point‖ ≤ ε

variable {E}

def scale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

theorem scale_small {ε : ℝ} (h : 0 < ε) : ∀ᶠ n in atTop, scale n < ε :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds h)

def constraints (a : ℕ → E) (b : ℕ → StrongDual ℝ E) (n : ℕ) (g : Ball E) :
    Set (Ball E) :=
  {f | (∀ i ≤ n, |ev f (a i) - ev g (a i)| < scale n) ∧
       ∀ i ≤ n, ∀ j ≤ n, dist (ev f) (b i) ≤ scale j → dist (ev g) (b i) ≤ scale j}

theorem constraints_nhds (a : ℕ → E) (b : ℕ → StrongDual ℝ E) (n : ℕ) (g : Ball E) :
    constraints a b n g ∈ 𝓝 g := by
  have he : ∀ᶠ f in 𝓝 g, ∀ i ≤ n, |ev f (a i) - ev g (a i)| < scale n := by
    refine (Set.finite_Iic n).eventually_all.mpr ?_
    intro i _
    have ht := (continuous_ev (a i)).tendsto g
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp ht _ (scale_pos n)
  have hc : ∀ᶠ f in 𝓝 g, ∀ i ≤ n, ∀ j ≤ n,
      dist (ev f) (b i) ≤ scale j → dist (ev g) (b i) ≤ scale j := by
    refine (Set.finite_Iic n).eventually_all.mpr (fun i _ ↦ ?_)
    refine (Set.finite_Iic n).eventually_all.mpr (fun j _ ↦ ?_)
    by_cases h : dist (ev g) (b i) ≤ scale j
    · exact Eventually.of_forall (fun _ _ ↦ h)
    · exact ((ev_closed (b i) (scale j)).isOpen_compl.eventually_mem
        (show g ∈ {f : Ball E | dist (ev f) (b i) ≤ scale j}ᶜ from h)).mono
          (fun _ hf h' ↦ (hf h').elim)
  exact he.and hc

theorem exists_system [SeparableSpace E] (hr : ReflexiveSpace E) : Nonempty (System E) := by
  haveI := dual_separable hr
  let a := denseSeq E
  let b := denseSeq (StrongDual ℝ E)
  obtain ⟨L, hrL, hfit⟩ := Level.system (constraints a b) (constraints_nhds a b)
  refine ⟨⟨L, hrL, ?_, ?_⟩⟩
  · intro x ε hε
    obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq E) x (ε / 3) (by linarith)
    change dist x (a i) < _ at hi
    rw [dist_eq_norm] at hi
    filter_upwards [eventually_ge_atTop i, scale_small (show 0 < ε / 3 by linarith)] with n hn hs
    intro c hc f hf
    have h := (hfit n c hc hf).1 i hn
    obtain ⟨h₁, h₂⟩ := abs_le.mp (ev_sub_le f x (a i))
    obtain ⟨h₃, h₄⟩ := abs_le.mp (ev_sub_le c.point x (a i))
    obtain ⟨h₅, h₆⟩ := abs_lt.mp h
    apply abs_le.mpr
    constructor <;> linarith
  · intro f ε hε
    obtain ⟨j, hj⟩ := (scale_small (show 0 < ε / 2 by linarith)).exists
    obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq (StrongDual ℝ E))
      (ev f) _ (scale_pos j)
    change dist (ev f) (b i) < _ at hi
    filter_upwards [eventually_ge_atTop i, eventually_ge_atTop j] with n hni hnj
    intro c hc hfc
    have h := (hfit n c hc hfc).2 i hni j hnj hi.le
    rw [← dist_eq_norm]
    have ht := dist_triangle_right (ev f) (ev c.point) (b i)
    linarith

end Kalton
