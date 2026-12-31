module

public import Nilsson.AllRanksTail
public import Nilsson.DefectLaw

/-!
# Exact rank law and deficiency bounds for all fixed and random linear parts

The forced image shifts rank, and the common kernel changes capacity
and the dimension gap. There is no injectivity hypothesis.
-/

@[expose] public section
noncomputable section

namespace Nilsson
open LinearMap Module

namespace AllRanks

def shifted (q m n off r : ℕ) := if off ≤ r then count q m n (r-off) else 0

theorem shifted_count (k V W : Type*) [Field k] [Finite k]
    [AddCommGroup V] [Module k V] [Finite V] [AddCommGroup W] [Module k W] [Finite W]
    (off r : ℕ) :
    Nat.card {f : V →ₗ[k] W // finrank k (range f) + off = r} =
      shifted (Nat.card k) (finrank k V) (finrank k W) off r := by
  unfold shifted
  split
  next h =>
    rw [← rank_count]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun f => by omega)
  next h =>
    let : IsEmpty {f : V →ₗ[k] W // finrank k (range f) + off = r} :=
      ⟨fun f => h (f.property ▸ Nat.le_add_left _ _)⟩
    exact Nat.card_of_isEmpty

theorem to_probability {q a b d : ℕ} (hq : 0 < q) (hb : 0 < b) (h : a * q^d ≤ 4*b) :
    (a : ℚ) / b ≤ 4 / (q : ℚ)^d := by
  rw [div_le_div_iff₀ (by exact_mod_cast hb) (pow_pos (by exact_mod_cast hq) _)]
  exact_mod_cast h

end AllRanks

namespace Defect
open AllRanks
variable {k V A W : Type*} [Field k] [Finite k]
  [AddCommGroup V] [Module k V] [Finite V] [AddCommGroup A] [Module k A]
  [AddCommGroup W] [Module k W] [Finite W]
  (p : V →ₗ[k] A) (T : V →ₗ[k] W)

/-- Counts for every target rank including ranks below the forced shift. -/
theorem all_ranks [Finite A] (r : ℕ) :
    let m := finrank k (V ⧸ ker p)
    let n := finrank k (W ⧸ forced p T)
    Nat.card {u : A →ₗ[k] W // finrank k (range (T + u.comp p)) = r} =
      shifted (Nat.card k) m n (finrank k (forced p T)) r *
        Nat.card k ^ (finrank k A * finrank k W - m*n) := by
  let : Finite (V ⧸ ker p) := Finite.of_surjective _ (ker p).mkQ_surjective
  let : Finite (W ⧸ forced p T) := Finite.of_surjective _ (forced p T).mkQ_surjective
  dsimp only
  rw [rank_law p T (· = r),shifted_count,noise_kernel_card]

/-- Retain the full Gaussian-binomial factor after transfer. -/
theorem deficiency_frame (d : ℕ) :
    let m := finrank k (V ⧸ ker p)
    let n := finrank k (W ⧸ forced p T)
    Nat.card {u : A →ₗ[k] W // finrank k (range (T + u.comp p)) + d ≤ capacity p T} *
      ways (Nat.card k) d d * Nat.card k ^ (d * max m n) ≤
      Nat.card (A →ₗ[k] W) * ways (Nat.card k) (min m n) d := by
  let : Finite (V ⧸ ker p) := Finite.of_surjective _ (ker p).mkQ_surjective
  let : Finite (W ⧸ forced p T) := Finite.of_surjective _ (forced p T).mkQ_surjective
  dsimp only
  rw [rank_law p T (fun r => r+d ≤ capacity p T), capacity_eq,all_card p T]
  simp_rw [Nat.add_right_comm _ (finrank k (forced p T)) d,Nat.add_le_add_iff_right]
  rw [Nat.mul_right_comm _ (Nat.card (ker (noise p T))),Nat.mul_right_comm _
    (Nat.card (ker (noise p T))),Nat.mul_right_comm _ (Nat.card (ker (noise p T)))]
  exact Nat.mul_le_mul_right _ (frame_bound k (V ⧸ ker p) (W ⧸ forced p T) d)

theorem deficiency_tail (d : ℕ) :
    Nat.card {u : A →ₗ[k] W // finrank k (range (T + u.comp p)) + d ≤ capacity p T} *
      Nat.card k ^ (d * (Nat.dist (finrank k V - finrank k (common p T)) (finrank k W) + d)) ≤
      4 * Nat.card (A →ₗ[k] W) := by
  rw [gap_eq,Nat.dist_eq_max_sub_min]
  exact simplify_bound Finite.one_lt_card min_le_max (deficiency_frame p T d)

theorem deficiency_probability [Finite A] (d : ℕ) :
    (Nat.card {u : A →ₗ[k] W // finrank k (range (T + u.comp p)) + d ≤ capacity p T} : ℚ) /
      Nat.card (A →ₗ[k] W) ≤ 4 / (Nat.card k : ℚ) ^
        (d * (Nat.dist (finrank k V - finrank k (common p T)) (finrank k W) + d)) := by
  let := finite_maps k A W
  exact to_probability Nat.card_pos Nat.card_pos (deficiency_tail p T d)

end Defect
end Nilsson
end
