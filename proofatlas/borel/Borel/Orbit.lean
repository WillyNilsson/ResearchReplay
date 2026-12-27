import Borel.Traffic

/-!
# Traffic on a set of net senders

If positive arrows from a nonempty set stay in the set and every point
there sends a net amount M, the supremum of the incoming totals gives
a stronger list bound than the single-neighbourhood obstruction.
-/

namespace BorelRepair
open Set
open scoped Classical

variable {X I : Type*} [Fintype I] (g : I → X ≃ X) (h : I → X → ℝ)
  {S : Set X} {M ε : ℝ}
  (hs : S.Nonempty) (hn : ∀ i x, 0 ≤ h i x)
  (hclosed : ∀ x ∈ S, ∀ i, 0 < h i x → g i x ∈ S)
  (hcap : ∀ x ∈ S, (∑ i, h i ((g i).symm x)) ≤ ε)

include hs hn hclosed hcap

/-- All the total and support conditions are pointwise. Only positive
arrows from S are required to stay in S. -/
theorem traffic_orbit (hM : 0 < M)
    (hdiv : ∀ x ∈ S, (∑ i, h i x) - (∑ i, h i ((g i).symm x)) = M) :
    M ≤ ((Fintype.card I : ℝ) - 1) * ε := by
  let incoming (x : X) := ∑ i, h i ((g i).symm x)
  let T := sSup (incoming '' S)
  have he : (incoming '' S).Nonempty := hs.image incoming
  have hb : ∀ t ∈ incoming '' S, t ≤ ε := by
    rintro _ ⟨x, hx, rfl⟩
    exact hcap x hx
  have ht : T ≤ ε := csSup_le he hb
  have upper (x : X) (hx : x ∈ S) : incoming x ≤ T :=
    le_csSup (show BddAbove (incoming '' S) from ⟨ε, hb⟩) ⟨x, hx, rfl⟩
  have ht0 : 0 ≤ T := by
    obtain ⟨x, hx⟩ := hs
    exact (Finset.sum_nonneg fun i _ => hn i _).trans (upper x hx)
  have hsup : T ≤ (Fintype.card I : ℝ) * T - M := by
    apply csSup_le he
    rintro _ ⟨x, hx, rfl⟩
    have harr (i : I) : h i x ≤ T := by
      by_cases hp : 0 < h i x
      · have lone := Finset.single_le_sum (f := fun j => h j ((g j).symm (g i x)))
          (fun j _ => hn j _) (Finset.mem_univ i)
        simp only [Equiv.symm_apply_apply] at lone
        exact lone.trans (upper _ (hclosed x hx i hp))
      · exact (le_of_not_gt hp).trans ht0
    have row : (∑ i, h i x) ≤ (Fintype.card I : ℝ) * T := by
      simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => harr i)
    change (∑ i, h i ((g i).symm x)) ≤ _
    linarith [hdiv x hx]
  have low : M ≤ ((Fintype.card I : ℝ) - 1) * T := by linarith
  have nonneg : 0 ≤ (Fintype.card I : ℝ) - 1 := by
    by_contra! hneg
    exact (not_lt_of_ge (low.trans (mul_nonpos_of_nonpos_of_nonneg hneg.le ht0))) hM
  exact low.trans (mul_le_mul_of_nonneg_left ht nonneg)

/-- In unit demand the surplus must be positive, and at least one more
than its reciprocal many motions are necessary. -/
theorem traffic_orbit_unit
    (hdiv : ∀ x ∈ S, (∑ i, h i x) - (∑ i, h i ((g i).symm x)) = 1) :
    0 < ε ∧ 1 + 1 / ε ≤ (Fintype.card I : ℝ) := by
  have bound := traffic_orbit g h hs hn hclosed hcap zero_lt_one hdiv
  have he : 0 < ε := by
    obtain ⟨x, hx⟩ := hs
    have h0 : 0 ≤ ε := (Finset.sum_nonneg fun i _ => hn i _).trans (hcap x hx)
    apply lt_of_le_of_ne h0
    intro hz
    rw [← hz, mul_zero] at bound
    exact one_pos.not_ge bound
  exact ⟨he, by linarith [(div_le_iff₀ he).mpr bound]⟩

end BorelRepair
