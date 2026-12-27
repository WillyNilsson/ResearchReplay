import Perfect.Short
import Perfect.Coarse

open Set MeasureTheory Filter Topology
noncomputable section

namespace PerfectCopies

private theorem patch_cost {m N : ℕ} (hm : 0 < m) (hN : 0 < N)
    (μ : Measure ℝ) [IsFiniteMeasure μ] {D : Finset (Fin (10*m))}
    (hD : (D.card:ℝ) ≤ 140*m/(N:ℝ)^2) {F : Fin (10*m) → Set ℝ}
    (hF : ∀ j, μ.real (F j) ≤ 3/m * μ.real univ) :
    μ.real (⋃ j ∈ D, F j) ≤ 420/N * μ.real univ := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hnn : (N:ℝ) ≤ N^2 := by nlinarith
  have hb : (D.card:ℝ) ≤ 140*m/(N:ℝ) :=
    hD.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hnn)
  have he := Finset.sum_le_card_nsmul D (fun j ↦ μ.real (F j)) _ (fun j _ ↦ hF j)
  rw [nsmul_eq_mul] at he
  refine ((measureReal_biUnion_finset_le D F).trans he).trans ?_
  have hmp := measureReal_nonneg (μ := μ) (s := univ)
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans_eq ?_
  field_simp
  ring

/-- For every prescribed finite Borel measure there are open sets of
arbitrarily small mass meeting all translated copies on the scale interval [1,2]. -/
theorem open_range {P : Set ℝ} (hP : Preperfect P) (hp : P.Nonempty)
    (μ : Measure ℝ) [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε) :
    ∃ H : Set ℝ, IsOpen H ∧ μ.real H < ε ∧
       ∀ t ∈ Icc (1:ℝ) 2, shifts P H t := by
  classical
  have hinf : P.Infinite := Set.Infinite.of_accPt (hP _ hp.choose_spec)
  obtain ⟨N,hN⟩ := exists_nat_gt (516*μ.real univ/ε)
  have hμ : 0 ≤ μ.real univ := measureReal_nonneg
  have hN' : 0 < N := by
    exact_mod_cast (show (0:ℝ) < N from lt_of_le_of_lt (by positivity) hN)
  obtain ⟨m,D,H,hm,hD,ho,hq,hc⟩ := coarse hinf hN' μ
  have he : 1/((10*m:ℕ):ℝ) ≤ 1/(10*(m:ℝ)) := by push_cast; exact le_rfl
  choose F hFo hFc hFq using fun j : Fin (10*m) ↦
    short hm (scale_bounds j).1 (scale_bounds j).2 (by positivity) he hP hp μ
  let G := ⋃ j ∈ D, F j
  have hg : IsOpen G := isOpen_iUnion (fun j ↦ isOpen_iUnion fun _ ↦ hFo j)
  refine ⟨H ∪ G, ho.union hg,?_,?_⟩
  · have hb := patch_cost hm hN' μ hD hFq
    refine lt_of_le_of_lt ((measureReal_union_le H G).trans (add_le_add hq hb)) ?_
    have hn' := (div_lt_iff₀ hε).mp hN
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_lt_iff₀ (by positivity)]
    linarith
  · intro t ht x
    obtain ⟨j,hj⟩ := scale_cover (by positivity : 0 < 10*m) ht
    by_cases h : j ∈ D
    · obtain ⟨a,ha,hy⟩ := hFc j t hj x
      exact ⟨a,ha,.inr (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨h,hy⟩⟩)⟩
    · obtain ⟨a,ha,hy⟩ := hc j h t hj x
      exact ⟨a,ha,.inl hy⟩

end PerfectCopies
