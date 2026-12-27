import Perfect.Grid

open Set MeasureTheory Filter Topology
noncomputable section

namespace PerfectCopies

private theorem grid_bound {M N : ℕ} (hN : 0 < N) {U V : Finset (Fin M)}
    (hU : U.card * N^6 ≤ N^2*N^2*(2*M)) (hV : (V.card:ℝ) ≤ 12*M/(N:ℝ)^2) :
    ((U ∪ V).card:ℝ) ≤ 14*M/(N:ℝ)^2 := by
  have hb : (U.card:ℝ) * N^6 ≤ (N:ℝ)^2*N^2*(2*M) := by exact_mod_cast hU
  have hc : (U.card:ℝ) ≤ 2*M/(N:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (N:ℝ)^4)
    linarith only [hb]
  have hu : ((U ∪ V).card:ℝ) ≤ (U.card:ℝ)+V.card :=
    by exact_mod_cast Finset.card_union_le U V
  simp only [div_eq_mul_inv] at *
  linarith

/-- Almost all intervals in a sufficiently fine scale grid are hit cheaply.
The construction is uniform in the translation and works for any finite measure. -/
theorem coarse {P : Set ℝ} (hP : P.Infinite) {N : ℕ} (hN : 0 < N)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ (m : ℕ) (D : Finset (Fin (10*m))) (H : Set ℝ),
      0 < m ∧ (D.card:ℝ) ≤ 140*m/(N:ℝ)^2 ∧
      IsOpen H ∧ μ.real H ≤ 96/N * μ.real univ ∧
      ∀ j ∉ D, covers P H (scale j) (1/((10*m:ℕ):ℝ)) := by
  let K := 12*N^6
  have hK : 0 < K := by unfold K; positivity
  let e := Set.Infinite.natEmbedding P hP
  let a (i : Fin (N^2)) : ℝ := e i.val
  have ha : Function.Injective a := fun _ _ he ↦
    Fin.ext (e.injective (Subtype.ext he))
  have ha' : ∀ i, a i ∈ P := fun i ↦ (e i.val).property
  obtain ⟨h,hh,hl⟩ := inner_mesh hK ha
  obtain ⟨m,hm,hu,hu'⟩ := outer_mesh hh a
  have hM : 0 < 10*m := by positivity
  have hL : ((N^6:ℕ):ℝ) * (12*h) ≤ K*h := by
    unfold K
    push_cast
    exact le_of_eq (by ring)
  obtain ⟨U,hU,hU'⟩ := collisions hM ha hL hl hu'
  obtain ⟨B,V,hB,hV,hcover⟩ := bin_cover hN (show K = 12*N^6 from rfl) hh ha' hu U hU'
  obtain ⟨r, hr⟩ := holes_cost hN (show K = 12*N^6 from rfl) hh B hB μ
  refine ⟨m,U ∪ V,holes h r B,hm,?_,holes_open _ _ _,hr,?_⟩
  · have hb := grid_bound hN hU hV
    push_cast at hb
    convert hb using 1
    ring
  · intro j hj
    exact hcover j (fun h ↦ hj (Finset.mem_union.mpr (.inl h)))
      (fun h ↦ hj (Finset.mem_union.mpr (.inr h))) r

end PerfectCopies
