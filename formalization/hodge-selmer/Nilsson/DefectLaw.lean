module

public import Nilsson.Defect

/-! All achievable ranks, with sharp finite counts at the top. -/
public section
noncomputable section
namespace Nilsson.Defect
open Module LinearMap

variable {k V A W : Type*} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup A] [Module k A]
  [AddCommGroup W] [Module k W]
  (p : V →ₗ[k] A) (T : V →ₗ[k] W)

section Attainment
variable [FiniteDimensional k V] [FiniteDimensional k W]

theorem exists_rank (r : ℕ) (h : r ≤ min (finrank k V) (finrank k W)) :
    ∃ f : V →ₗ[k] W, finrank k (range f) = r := by
  have he : finrank k (Fin r → k) = r := by simp
  rw [← he] at h
  obtain ⟨a,ha⟩ := finrank_le_iff_exists_linearMap.mp (le_min_iff.mp h).1
  obtain ⟨b,hb⟩ := finrank_le_iff_exists_linearMap.mp (le_min_iff.mp h).2
  obtain ⟨c,hc⟩ := a.exists_leftInverse_of_injective (ker_eq_bot.mpr ha)
  have hc' : Function.Surjective c := fun x => ⟨a x,DFunLike.congr_fun hc x⟩
  refine ⟨b.comp c,?_⟩
  rw [range_comp_of_range_eq_top _ (range_eq_top.mpr hc'),finrank_range_of_inj hb,he]

/-- Every rank in the indicated closed interval occurs, over any field. -/
theorem attainable (r : ℕ) :
    (∃ u : A →ₗ[k] W, finrank k (range (T + u.comp p)) = r) ↔
      finrank k (forced p T) ≤ r ∧ r ≤ capacity p T := by
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨by rw [rank_formula]; omega,rank_le p T u⟩
  rintro ⟨hr,ht⟩
  rw [capacity_eq] at ht
  obtain ⟨f,hf⟩ := exists_rank (k := k) (V := V ⧸ ker p) (W := W ⧸ forced p T)
    (r - finrank k (forced p T)) (by omega)
  obtain ⟨u,hu⟩ := noise_surjective p T (f - base p T)
  refine ⟨u,?_⟩
  rw [rank_formula,induced,hu,add_sub_cancel,hf,Nat.sub_add_cancel hr]

theorem exists_full :
    (∃ u : A →ₗ[k] W, finrank k (range (T + u.comp p)) = min (finrank k V) (finrank k W)) ↔
      finrank k (common p T) ≤ finrank k V - finrank k W := by
  rw [attainable,← full_iff]
  have h := capacity_eq p T
  have ht : capacity p T ≤ min (finrank k V) (finrank k W) :=
    min_le_min (Nat.sub_le _ _) le_rfl
  omega

end Attainment

section Count
variable [Finite V] [Finite W]

omit [Finite W] in
theorem rank_law (P : ℕ → Prop) :
    Nat.card {u : A →ₗ[k] W // P (finrank k (range (T + u.comp p)))} =
    Nat.card {f : (V ⧸ ker p) →ₗ[k] (W ⧸ forced p T) //
      P (finrank k (range f) + finrank k (forced p T))} * Nat.card (ker (noise p T)) := by
  rw [← induced_event_card p T (fun f => P (finrank k (range f) + finrank k (forced p T)))]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun u => by rw [rank_formula])

variable [Finite k] [Finite A]

theorem maximal_exact :
    let m := finrank k (V ⧸ ker p)
    let n := finrank k (W ⧸ forced p T)
    Nat.card {u : A →ₗ[k] W // finrank k (range (T + u.comp p)) = capacity p T} =
      (∏ i : Fin (min m n), (Nat.card k ^ max m n - Nat.card k ^ i.val)) *
        Nat.card k ^ (finrank k A * finrank k W - m * n) := by
  let : Finite (V ⧸ ker p) := Finite.of_surjective _ (ker p).mkQ_surjective
  let : Finite (W ⧸ forced p T) := Finite.of_surjective _ (forced p T).mkQ_surjective
  dsimp only
  rw [← uniform_rank_exact k (V ⧸ ker p) (W ⧸ forced p T), ← noise_kernel_card,
      rank_law p T (· = capacity p T),capacity_eq]
  simp only [Nat.add_right_cancel_iff]

omit [Finite A] in
theorem failure_bound :
    Nat.card {u : A →ₗ[k] W // finrank k (range (T + u.comp p)) < capacity p T} *
      Nat.card k ^ Nat.dist (finrank k V - finrank k (common p T)) (finrank k W) ≤
      Nat.card (A →ₗ[k] W) := by
  let : Finite (V ⧸ ker p) := Finite.of_surjective _ (ker p).mkQ_surjective
  let : Finite (W ⧸ forced p T) := Finite.of_surjective _ (forced p T).mkQ_surjective
  rw [rank_law p T (· < capacity p T),capacity_eq,gap_eq,all_card p T,Nat.mul_right_comm]
  simp only [Nat.add_lt_add_iff_right]
  exact Nat.mul_le_mul_right _ (uniform_rank_bound k (V ⧸ ker p) (W ⧸ forced p T))

theorem failure_probability :
    (Nat.card {u : A →ₗ[k] W // finrank k (range (T + u.comp p)) < capacity p T} : ℚ) /
      Nat.card (A →ₗ[k] W) ≤
      1 / (Nat.card k : ℚ) ^ Nat.dist (finrank k V - finrank k (common p T)) (finrank k W) := by
  have hc : 0 < Nat.card (A →ₗ[k] W) := by
    rw [uniform_map_count]
    exact pow_pos Nat.card_pos _
  have hq : (0 : ℚ) < Nat.card k := by exact_mod_cast (Nat.card_pos (α := k))
  rw [div_le_div_iff₀ (by exact_mod_cast hc) (pow_pos hq _), one_mul]
  exact_mod_cast failure_bound p T

end Count
end Nilsson.Defect
