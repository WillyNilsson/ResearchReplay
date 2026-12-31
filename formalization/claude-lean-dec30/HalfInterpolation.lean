import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# HalfInterpolation

This formalizes the finite polynomial interpolation step used in Section 6
("Finite orbits force equality") of the manuscript.

Suppose a finite family of vectors `v i` with scalars `c i` satisfies
`∑ i, c i ^ s • v i ∈ A` for every `s < card ι`. Suppose also that `c i0`
differs from every other `c i`. Then `v i0 ∈ A`. Collisions among the
`c i` with `i ≠ i0` are allowed.

The proof does not assume a Lagrange combination. It kills the terms one
at a time with linear factors `(c i - c j)`.
-/

namespace HalfInterpolation

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [DecidableEq ι]

/-- Core killing lemma, by induction on the finset `T` of "other" indices. -/
theorem kill_terms (A : Submodule K V) (c : ι → K) (i0 : ι) (T : Finset ι) :
    ∀ w : ι → V, i0 ∉ T → (∀ i ∈ T, c i ≠ c i0) →
      (∀ s, s ≤ T.card → ∑ i ∈ insert i0 T, c i ^ s • w i ∈ A) → w i0 ∈ A := by
  refine Finset.induction_on T ?_ ?_
  · intro w _ _ hA
    have := hA 0 (Nat.zero_le _)
    simpa using this
  · intro j T hj ih w h0 hne hA
    have hj0 : j ≠ i0 := by
      intro h
      apply h0
      rw [← h]
      exact Finset.mem_insert_self _ _
    have hcj : c i0 - c j ≠ 0 :=
      sub_ne_zero.mpr (fun h => hne j (Finset.mem_insert_self j T) h.symm)
    have h0T : i0 ∉ T := fun h => h0 (Finset.mem_insert_of_mem h)
    have hneT : ∀ i ∈ T, c i ≠ c i0 := fun i hi => hne i (Finset.mem_insert_of_mem hi)
    have hjT : j ∉ insert i0 T := by
      intro h
      rw [Finset.mem_insert] at h
      rcases h with h | h
      · exact hj0 h
      · exact hj h
    have hcard : (insert j T).card = T.card + 1 := by
      rw [Finset.card_insert_eq_ite]
      simp [hj]
    have key := ih (fun i => (c i - c j) • w i) h0T hneT ?_
    · have e : w i0 = (c i0 - c j)⁻¹ • ((c i0 - c j) • w i0) := by
        rw [smul_smul, inv_mul_cancel₀ hcj, one_smul]
      rw [e]
      exact A.smul_mem _ key
    · intro s hs
      show (∑ i ∈ insert i0 T, c i ^ s • ((c i - c j) • w i)) ∈ A
      have hset : insert i0 (insert j T) = insert j (insert i0 T) := by
        ext x
        simp only [Finset.mem_insert]
        tauto
      have e1 : ∑ i ∈ insert i0 T, c i ^ s • ((c i - c j) • w i)
          = ∑ i ∈ insert i0 (insert j T), c i ^ s • ((c i - c j) • w i) := by
        rw [hset, Finset.sum_insert hjT]
        simp
      have e2 : ∑ i ∈ insert i0 (insert j T), c i ^ s • ((c i - c j) • w i)
          = ∑ i ∈ insert i0 (insert j T), c i ^ (s + 1) • w i
            - c j • ∑ i ∈ insert i0 (insert j T), c i ^ s • w i := by
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [smul_smul, smul_smul, ← sub_smul]
        congr 1
        ring
      rw [e1, e2]
      exact A.sub_mem (hA (s + 1) (by omega)) (A.smul_mem _ (hA s (by omega)))

/-- Scope: the full finite interpolation step over a field. The hypothesis
`∑ c_i^s • v_i ∈ A` holds for every `s < card ι`. `c i0` differs from every
other `c i`, and collisions away from `i0` are allowed. Conclusion: `v i0 ∈ A`. -/
theorem interpolation [Fintype ι] (A : Submodule K V) (c : ι → K) (v : ι → V) (i0 : ι)
    (hsep : ∀ i, i ≠ i0 → c i ≠ c i0)
    (hA : ∀ s, s < Fintype.card ι → ∑ i, c i ^ s • v i ∈ A) : v i0 ∈ A := by
  have hnot : i0 ∉ Finset.univ.erase i0 := by simp
  refine kill_terms A c i0 (Finset.univ.erase i0) v hnot ?_ ?_
  · intro i hi
    exact hsep i (Finset.ne_of_mem_erase hi)
  · intro s hs
    rw [Finset.insert_erase (Finset.mem_univ i0)]
    apply hA
    have h1 : (Finset.univ.erase i0).card = Fintype.card ι - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have h2 : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i0⟩
    omega

/-- Scope: the finite group-orbit specialization. `G` acts on `X` and the
orbit of `x` is finite. `c` is a separating function on the orbit: `c y ≠ c x`
for every other orbit point `y`. In the manuscript `c y = (v, y)` and `J y = J'y`.
If all orbit power sums lie in `A`, then `J x ∈ A`. -/
theorem orbit_interpolation {G X : Type*} [Group G] [MulAction G X]
    (A : Submodule K V) (x : X) [Fintype (MulAction.orbit G x)]
    (c : X → K) (J : X → V)
    (hsep : ∀ y ∈ MulAction.orbit G x, y ≠ x → c y ≠ c x)
    (hA : ∀ s, s < Fintype.card (MulAction.orbit G x) →
      ∑ y : MulAction.orbit G x, c y ^ s • J y ∈ A) : J x ∈ A := by
  classical
  exact interpolation A (fun y : MulAction.orbit G x => c y) (fun y => J y)
    ⟨x, MulAction.mem_orbit_self x⟩
    (fun y hy => hsep y y.2 (fun h => hy (Subtype.ext h))) hA

end HalfInterpolation

#print axioms HalfInterpolation.kill_terms
#print axioms HalfInterpolation.interpolation
#print axioms HalfInterpolation.orbit_interpolation
