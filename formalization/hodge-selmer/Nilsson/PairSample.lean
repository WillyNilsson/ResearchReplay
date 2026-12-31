module

public import Nilsson.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sampling a distinguished pair in Lemma `lem:ramsey`

Each nonzero coefficient pattern can select its own pair. The sample
space is the same for all patterns, but its decompositions into fibers
may differ. Fiber sizes need not be constant.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Obstruction
open Finset
open scoped Classical BigOperators

section Pair
variable {E J Z : Type*} [AddCommGroup E] [Module F E]

/-- The selected pair extends the list fixed by the rest of the sample. -/
def IndependentPair (u : J → E) (p : E × E) : Prop :=
  LinearIndependent F (Sum.elim u ![p.1,p.2])

/-- Rest data together with an admissible ordered pair. -/
abbrev PairSpace (u : Z → J → E) :=
  Σ z : Z, {p : E × E // IndependentPair (u z) p}

variable [Fintype E] [Fintype J]

/-- The elementary relation estimate in `Box` shows that restricting to
independent extensions removes at most half the unrestricted pairs. -/
theorem pair_survival (u : J → E) (hu : LinearIndependent F u)
    (hsize : (2 : ℝ) ^ (Fintype.card J + 2) / Fintype.card E ≤ 1 / 2) :
    (Fintype.card (E × E) : ℝ) ≤
      2 * Fintype.card {p : E × E // IndependentPair u p} := by
  have dep : Box.density (fun p : E × E => ¬ IndependentPair u p) ≤ 1 / 2 := by
    have equiv : Box.density (fun p : E × E => ¬ IndependentPair u p) =
        Box.density (fun v : Fin 2 → E => ¬ LinearIndependent F (Sum.elim u v)) := by
      exact Fintype.expect_equiv (finTwoArrowEquiv E).symm _ _ (fun p => rfl)
    rw [equiv]
    exact (Box.dependent_bound (I := Fin 2) u hu).trans (by simpa only [Fintype.card_fin])
  unfold Box.density at dep
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ (by positivity)] at dep
  have eq : ∑ p, Box.hit (¬ IndependentPair u p) =
      (Fintype.card {p // ¬ IndependentPair u p} : ℝ) := by
    rw [Fintype.card_subtype, ← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : IndependentPair u p <;> simp [h, Box.hit]
  rw [eq, Fintype.card_subtype_compl,
    Nat.cast_sub (Fintype.card_subtype_le _)] at dep
  linarith

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] [Fintype Z]

/-- The loss from requiring independence is at most a factor two. Summing
over rest data before normalizing retains their exact sampling weights. -/
theorem sampled_pair_bound (u : Z → J → E) (hu : ∀ z, LinearIndependent F (u z))
    (e : Ω ≃ PairSpace u) (Bad : Ω → Prop) (D : Z → E × E → Prop)
    (hD : ∀ z p, Bad (e.symm ⟨z,p⟩) → D z p.val)
    (δ : ℝ) (hδ : 0 ≤ δ) (densityD : ∀ z, Box.density (D z) ≤ δ)
    (hsize : (2 : ℝ) ^ (Fintype.card J + 2) / Fintype.card E ≤ 1 / 2) :
    Box.density Bad ≤ 2 * δ := by
  have fiber (z : Z) :
      ∑ p : {p : E × E // IndependentPair (u z) p}, Box.hit (Bad (e.symm ⟨z,p⟩)) ≤
        2 * δ * Fintype.card {p : E × E // IndependentPair (u z) p} := by
    have hd := densityD z
    unfold Box.density at hd
    rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ (by positivity)] at hd
    calc
      _ ≤ ∑ p : {p : E × E // IndependentPair (u z) p}, Box.hit (D z p.val) := by
        apply Finset.sum_le_sum
        intro p _
        by_cases hb : Bad (e.symm ⟨z,p⟩)
        · simp [Box.hit, hb, hD z p hb]
        · rw [Box.hit, ite_eq_right hb]
          exact Box.hit_nonneg _
      _ ≤ ∑ p, Box.hit (D z p) := by
        rw [← Fintype.sum_subtype_add_sum_subtype (IndependentPair (u z))
          (fun p => Box.hit (D z p))]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Box.hit_nonneg _)
      _ ≤ δ * Fintype.card (E × E) := hd
      _ ≤ δ * (2 * Fintype.card {p : E × E // IndependentPair (u z) p}) :=
        mul_le_mul_of_nonneg_left (pair_survival _ (hu z) hsize) hδ
      _ = _ := by ring
  unfold Box.density
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ (by positivity),
    ← Equiv.sum_comp e.symm (fun ω => Box.hit (Bad ω)), Fintype.sum_sigma,
    Fintype.card_congr e, Fintype.card_sigma, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun z _ => fiber z

end Pair

section Union
variable {Ω C : Type*} [Fintype Ω] [Nonempty Ω] [Fintype C]
    (E J Z : C → Type*) [∀ c, AddCommGroup (E c)] [∀ c, Module F (E c)]
    [∀ c, Fintype (E c)] [∀ c, Fintype (J c)] [∀ c, Fintype (Z c)]

/-- Union bound on the common sample space. The choice of distinguished
pair, vector space, fixed indices and rest data may all depend on the
coefficient pattern. No independence across patterns is needed. -/
theorem pair_sampling (u : ∀ c, Z c → J c → E c)
    (hu : ∀ c z, LinearIndependent F (u c z)) (e : ∀ c, Ω ≃ PairSpace (u c))
    (Bad : C → Ω → Prop) (D : ∀ c, Z c → E c × E c → Prop)
    (hD : ∀ c z p, Bad c ((e c).symm ⟨z,p⟩) → D c z p.val)
    (δ : ℝ) (hδ : 0 ≤ δ) (densityD : ∀ c z, Box.density (D c z) ≤ δ)
    (hsize : ∀ c, (2 : ℝ) ^ (Fintype.card (J c) + 2) / Fintype.card (E c) ≤ 1 / 2) :
    Box.density (fun ω => ∃ c, Bad c ω) ≤ Fintype.card C * 2 * δ := by
  calc
    _ ≤ 𝔼 ω, ∑ c, Box.hit (Bad c ω) := by
      apply expect_le_expect
      intro ω _
      by_cases h : ∃ c, Bad c ω
      · obtain ⟨c, hc⟩ := h
        have h := Finset.single_le_sum (f := fun i => Box.hit (Bad i ω))
          (fun _ _ => Box.hit_nonneg _) (mem_univ c)
        have ex : ∃ i, Bad i ω := ⟨c, hc⟩
        simpa [Box.hit, ex, hc] using h
      · rw [Box.hit, ite_eq_right h]
        exact sum_nonneg fun _ _ => Box.hit_nonneg _
    _ = ∑ c, Box.density (Bad c) := by rw [expect_sum_comm]; rfl
    _ ≤ ∑ _ : C, 2 * δ := Finset.sum_le_sum fun c _ =>
      sampled_pair_bound _ (hu c) (e c) (Bad c) (D c) (hD c) δ hδ (densityD c) (hsize c)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]

end Union

/-- A common positive tolerance for all unrestricted pair estimates
suffices for any desired bound on the final failure probability. -/
theorem pair_sampling_eps (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {Ω C : Type*} [Fintype Ω] [Nonempty Ω] [Fintype C], Fintype.card C ≤ d →
      ∀ (E J Z : C → Type*) [∀ c, AddCommGroup (E c)] [∀ c, Module F (E c)]
        [∀ c, Fintype (E c)] [∀ c, Fintype (J c)] [∀ c, Fintype (Z c)]
        (u : ∀ c, Z c → J c → E c)
        (_ : ∀ c z, LinearIndependent F (u c z)) (e : ∀ c, Ω ≃ PairSpace (u c))
        (Bad : C → Ω → Prop) (D : ∀ c, Z c → E c × E c → Prop),
      (∀ c z p, Bad c ((e c).symm ⟨z,p⟩) → D c z p.val) →
      (∀ c z, Box.density (D c z) ≤ δ) →
      (∀ c, (2 : ℝ) ^ (Fintype.card (J c) + 2) / Fintype.card (E c) ≤ 1 / 2) →
      Box.density (fun ω => ∃ c, Bad c ω) < ε := by
  let δ := ε / (d * 2 + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hδ, ?_⟩
  intro Ω C _ _ _ hd E J Z _ _ _ _ _ u hu e Bad D hD densityD hsize
  apply lt_of_le_of_lt (pair_sampling E J Z u hu e Bad D hD δ hδ.le densityD hsize)
  have hc : (Fintype.card C : ℝ) ≤ d := by exact_mod_cast hd
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (by norm_num : (0 : ℝ) ≤ 2)) hδ.le)
  have he : (d * 2 + 1) * δ = ε := by
    unfold δ
    rw [mul_div_cancel₀ _ (by positivity)]
  linarith

end Nilsson.Obstruction
end
