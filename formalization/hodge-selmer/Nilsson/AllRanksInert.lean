module

public import Nilsson.AllRanksDefect
public import Nilsson.InertRank

/-!
# Every attainable rank in the constrained inert-coordinate experiment

Uniform solutions of the original affine system give the shifted law
including the fixed rows and the forced rank. The support bound on
the deleted coordinates is the only combinatorial hypothesis.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Inert
open Module LinearMap Matrix AllRanks

variable {k ι κ I ρ V B W : Type*} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup B] [Module k B]
  [AddCommGroup W] [Module k W]

namespace System
variable (s : System k I V B W) [Finite V] [Finite W]

omit [Finite W] in
def floorRank := finrank k (range s.fixed) + finrank k (forced s.p s.T)

def ceilingRank := finrank k (range s.fixed) + Defect.capacity s.p s.T

omit [Finite W] in
theorem rank_offset (u : Gauge k I →ₗ[k] W) :
    finrank k (range (s.stacked u)) = finrank k (range (induced s.p s.T u)) + s.floorRank := by
  rw [s.rank_stacked,Defect.rank_formula,floorRank]
  omega

theorem ceiling_eq :
    s.ceilingRank = min (finrank k (ker s.fixed ⧸ ker s.p)) (finrank k (W ⧸ forced s.p s.T)) +
      s.floorRank := by
  rw [ceilingRank,Defect.capacity_eq,floorRank]
  omega

omit [Finite W] in
theorem ceiling_le : s.ceilingRank ≤ s.capacity := by
  have he := s.fixed.finrank_range_add_finrank_ker
  unfold ceilingRank Defect.capacity capacity
  omega

theorem rank_interval (u : Gauge k I →ₗ[k] W) :
    s.floorRank ≤ finrank k (range (s.stacked u)) ∧
    finrank k (range (s.stacked u)) ≤ s.ceilingRank := by
  constructor
  · rw [s.rank_offset]; omega
  rw [ceilingRank,s.rank_stacked]
  exact Nat.add_le_add_left (Defect.rank_le s.p s.T u) _

end System

variable [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I]
  (M : Matrix ι κ k) (b : ι → k) (D : Finset κ)
  (e : ρ × I ≃ D) (w : (ρ → k) ≃ₗ[k] W) (s : System k I V B W)
  [Finite k] [Finite V] [Finite W]

/-- Every rank in the closed interval, even if a common kernel is present. -/
theorem rank_attainable (h : SupportBound M D) (r : ℕ) :
    (∃ x : Solutions M b, finrank k (range (test M b D e w s x)) = r) ↔
      s.floorRank ≤ r ∧ r ≤ s.ceilingRank := by
  constructor
  · rintro ⟨x,rfl⟩
    exact s.rank_interval _
  rintro ⟨hl,hu⟩
  rw [System.floorRank] at hl
  rw [System.ceilingRank] at hu
  obtain ⟨u,he⟩ := (Defect.attainable s.p s.T (r - finrank k (range s.fixed))).mpr
    ⟨by omega,by omega⟩
  have hp := raw_fiber M b D e w h u
  have hn : 0 < Nat.card {x : Solutions M b // rawMap M b D e w x = u} :=
    hp.symm ▸ (pow_pos Nat.card_pos _)
  obtain ⟨⟨x,hx⟩⟩ := Nat.card_pos_iff.mp hn |>.1
  refine ⟨x,?_⟩
  rw [test,hx,s.rank_stacked,he]
  omega

/-- Exact raw sample count at any rank. The final multiplier accounts for
the raw coordinates that remain after imposing the original equations. -/
theorem all_ranks (h : SupportBound M D) (r : ℕ) :
    let m := finrank k (ker s.fixed ⧸ ker s.p)
    let n := finrank k (W ⧸ forced s.p s.T)
    Nat.card {x : Solutions M b // finrank k (range (test M b D e w s x)) = r} =
      shifted (Nat.card k) m n s.floorRank r *
        Nat.card k ^ (Fintype.card I * finrank k W - m*n) *
        Nat.card k ^ (Fintype.card κ - (Fintype.card ι + D.card)) := by
  let : Finite (ker s.fixed ⧸ ker s.p) := Finite.of_surjective _ (ker s.p).mkQ_surjective
  let : Finite (W ⧸ forced s.p s.T) := Finite.of_surjective _ (forced s.p s.T).mkQ_surjective
  dsimp only
  unfold test
  simp_rw [s.rank_offset]
  rw [quotient_event M b D e w s h (fun f => finrank k (range f) + s.floorRank = r),
    shifted_count,noise_kernel_card,gauge_dim]

/-- The subspace union bound for arbitrary target deficiency. -/
theorem deficiency_frame (h : SupportBound M D) (d : ℕ) :
    let m := finrank k (ker s.fixed ⧸ ker s.p)
    let n := finrank k (W ⧸ forced s.p s.T)
    Nat.card {x : Solutions M b // finrank k (range (test M b D e w s x)) + d ≤
      s.ceilingRank} * ways (Nat.card k) d d * Nat.card k ^ (d * max m n) ≤
      Nat.card (Solutions M b) * ways (Nat.card k) (min m n) d := by
  let := finite_maps k (Gauge k I) W
  dsimp only
  unfold test System.ceilingRank
  simp_rw [s.rank_stacked,Nat.add_assoc (finrank k (range s.fixed)),Nat.add_le_add_iff_left]
  rw [raw_event M b D e w h (fun u =>
    finrank k (range (s.T + u.comp s.p)) + d ≤ Defect.capacity s.p s.T),
    fiber_all _ _ (raw_fiber M b D e w h)]
  have he := Nat.mul_le_mul_right (Nat.card k ^ (Fintype.card κ - (Fintype.card ι + D.card)))
    (Defect.deficiency_frame s.p s.T d)
  convert he using 1 <;> ac_rfl

theorem deficiency_tail (h : SupportBound M D) (d : ℕ) :
    Nat.card {x : Solutions M b // finrank k (range (test M b D e w s x)) + d ≤
      s.ceilingRank} * Nat.card k ^ (d * (Nat.dist
        (finrank k (ker s.fixed) - finrank k (Defect.common s.p s.T)) (finrank k W) + d)) ≤
      4 * Nat.card (Solutions M b) := by
  rw [Defect.gap_eq,Nat.dist_eq_max_sub_min]
  exact simplify_bound Finite.one_lt_card min_le_max (deficiency_frame M b D e w s h d)

theorem deficiency_probability (h : SupportBound M D) (d : ℕ) :
    (Nat.card {x : Solutions M b // finrank k (range (test M b D e w s x)) + d ≤
      s.ceilingRank} : ℚ) / Nat.card (Solutions M b) ≤ 4 / (Nat.card k : ℚ) ^
        (d * (Nat.dist (finrank k (ker s.fixed) - finrank k (Defect.common s.p s.T))
          (finrank k W) + d)) := by
  obtain ⟨x,hx,_⟩ := solve_with_prescribed M D h b 0
  let : Nonempty (Solutions M b) := ⟨⟨x,hx⟩⟩
  exact to_probability Nat.card_pos Nat.card_pos (deficiency_tail M b D e w s h d)

end Nilsson.Inert
end
