import WSC.Charge

/-!
# Averaging over consecutive blocks of choices

For a compact family K of scalar sequences we will build plans of
any prescribed mass, with a simultaneous small charge on K. This file
gives the induction step. The next file justifies the induction.
-/
noncomputable section
open Set Filter
namespace WSC
variable {A : Type*}

def Good (F : A → ℕ → ℝ) (η : ℝ) (K : Set A) : Prop :=
  ∀ (q : ℚ≥0) (e : ℝ), 0 < e → ∃ T : Plan, ∀ᶠ x in T.run [],
    mass x = (q : ℝ) ∧ lastWeight x ≤ e ∧ ∀ a ∈ K, charge (F a) η x ≤ e

def part (F : A → ℕ → ℝ) (η : ℝ) (K : Set A) (b t : ℕ) :=
  {a | a ∈ K ∧ Osc (F a) η b t}

variable {F : A → ℕ → ℝ} {K : Set A} {η : ℝ} {b : ℕ}

theorem good_empty (F : A → ℕ → ℝ) (η : ℝ) : Good F η ∅ := by
  intro q e he
  refine ⟨.ask q (fun _ ↦ .ask 0 (fun _ ↦ .stop)), ?_⟩
  rw [Plan.at_ask]
  apply Eventually.of_forall
  intro i
  rw [Plan.at_ask]
  apply Eventually.of_forall
  intro j
  rw [Plan.at_stop]
  simp [mass,lastWeight,he.le]

theorem cutoffs (x : Trace) : ∃ t : ℕ, ∀ a ∈ x, a.1 ≤ t := by
  obtain ⟨t,ht⟩ := (x.finite_toSet.image Prod.fst).bddAbove
  exact ⟨t,fun a ha ↦ ht ⟨a,ha,rfl⟩⟩

/-- Each new block is optimized for the tests that have already oscillated.
For a test still quiet, all previous charges cost at most one final weight. -/
theorem chunks (h : ∀ t, Good F η (part F η K b t)) (u : ℚ≥0) {e : ℝ} (he : 0 < e)
    (n : ℕ) : ∃ T : Plan, ∀ᶠ x in T.run [],
      mass x = (n : ℝ) * (u : ℝ) ∧ lastWeight x ≤ e ∧
        ∀ a ∈ K, charge (F a) η x ≤ (n : ℝ)*e + (u : ℝ) := by
  induction n with
  | zero =>
    refine ⟨.stop,Plan.at_stop.mpr ?_⟩
    simp [he.le,mass,lastWeight,charge,NNRat.cast_nonneg]
  | succ n ih =>
    obtain ⟨T,hT⟩ := ih
    choose t ht using cutoffs
    choose g hg using fun x ↦ h (t x) u e he
    refine ⟨T.chain g [],?_⟩
    rw [Plan.chain_ae]
    filter_upwards [hT,T.late b [] (by simp)] with x hx hx'
    rw [Plan.append]
    filter_upwards [hg x] with y hy
    refine ⟨?_,last_append hy.2.1 hx.2.1,fun a ha ↦ ?_⟩
    · rw [mass_append, hx.1, hy.1, Nat.cast_succ,add_mul,one_mul]
    · apply (charge_append _ _ _ _).trans
      rw [Nat.cast_succ]
      by_cases ho : Osc (F a) η b (t x)
      · linarith [hx.2.2 a ha,hy.2.2 a ⟨ha,ho⟩]
      · rw [quiet_charge ho (fun p hp ↦ ⟨hx' p hp,ht x p hp⟩)]
        have hh := (charge_le (F a) η y).trans hy.1.le
        linarith [hx.2.1, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) he.le]

theorem good_step (h : ∀ t, Good F η (part F η K b t)) : Good F η K := by
  intro q e he
  have he2 : 0 < e / 2 := by positivity
  obtain ⟨m, hm⟩ := exists_nat_gt ((q : ℝ) / (e/2))
  have hm0 : 0 < (m : ℝ) := lt_of_le_of_lt (by positivity) hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from Nat.cast_pos.mp hm0)
  let u := q / (m : ℚ≥0)
  have heq : (u : ℝ) = (q : ℝ) / m := by simp [u]
  have hu : (u : ℝ) < e/2 := by
    rw [heq, div_lt_iff₀ hm0, mul_comm]
    exact (div_lt_iff₀ he2).mp hm
  have he' : 0 < e / 2 / m := by positivity
  obtain ⟨T, hT⟩ := chunks h u he' m
  refine ⟨T,?_⟩
  filter_upwards [hT] with x hx
  obtain ⟨h₁,h₂,h₃⟩ := hx
  refine ⟨?_,?_,?_⟩
  · rw [h₁,heq,mul_div_cancel₀ _ hm0.ne']
  · apply h₂.trans
    rw [div_le_iff₀ hm0]
    nlinarith
  · intro a ha
    apply (h₃ a ha).trans
    rw [mul_div_cancel₀ _ hm0.ne']
    linarith

end WSC
