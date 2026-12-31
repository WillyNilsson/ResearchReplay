module

public import Nilsson.AllRanksInert

/-!
# Exact probabilities, with both constant multiplicities cancelled

Even in the presence of dependent fixed terms, only the quotient
dimensions and the rank offset enter the normalized rank law.
-/

@[expose] public section
noncomputable section

namespace Nilsson
open Module LinearMap Matrix AllRanks

namespace AllRanks

def probability (q m n off r : ℕ) : ℚ := (shifted q m n off r : ℚ) / (q : ℚ)^(m*n)

theorem probability_zero_below {q m n off r : ℕ} (h : r < off) :
    probability q m n off r = 0 := by
  simp [probability,shifted,h.not_ge]

theorem probability_zero_above {q m n off r : ℕ} (h : min m n + off < r) :
    probability q m n off r = 0 := by
  have he : off ≤ r := by omega
  rw [probability,shifted,ite_eq_left he,count]
  rcases le_total m n with hl | hl
  · rw [ways_zero (by omega : m < r-off), zero_mul,Nat.zero_div,Nat.cast_zero,zero_div]
  rw [ways_zero (by omega : n < r-off), mul_zero,Nat.zero_div,Nat.cast_zero,zero_div]

theorem cancel_fiber (a b c : ℕ) (hc : 0 < c) :
    ((a*c : ℕ) : ℚ) / ((b*c : ℕ) : ℚ) = (a : ℚ) / (b : ℚ) := by
  rw [Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ (by exact_mod_cast hc.ne')]

end AllRanks

variable {k V A W : Type*} [Field k] [Finite k]
  [AddCommGroup V] [Module k V] [Finite V] [AddCommGroup A] [Module k A]
  [AddCommGroup W] [Module k W] [Finite W]

theorem Defect.rank_probability [Finite A] (p : V →ₗ[k] A) (T : V →ₗ[k] W) (r : ℕ) :
    (Nat.card {u : A →ₗ[k] W // finrank k (range (T + u.comp p)) = r} : ℚ) /
      Nat.card (A →ₗ[k] W) =
    probability (Nat.card k) (finrank k (V ⧸ ker p)) (finrank k (W ⧸ forced p T))
      (finrank k (forced p T)) r := by
  let : Finite (V ⧸ ker p) := Finite.of_surjective _ (ker p).mkQ_surjective
  let : Finite (W ⧸ forced p T) := Finite.of_surjective _ (forced p T).mkQ_surjective
  let := finite_maps k A W
  rw [Defect.rank_law p T (· = r),all_card p T, cancel_fiber _ _ _ Nat.card_pos,
    shifted_count,uniform_map_count,Nat.cast_pow,probability]

namespace Inert
variable {ι κ I ρ B : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  [Fintype I] [DecidableEq I] [AddCommGroup B] [Module k B]
  (M : Matrix ι κ k) (b : ι → k) (D : Finset κ)
  (e : ρ × I ≃ D) (w : (ρ → k) ≃ₗ[k] W) (s : System k I V B W)

theorem rank_probability (h : SupportBound M D) (r : ℕ) :
    (Nat.card {x : Solutions M b // finrank k (range (test M b D e w s x)) = r} : ℚ) /
      Nat.card (Solutions M b) =
    probability (Nat.card k) (finrank k (ker s.fixed ⧸ ker s.p))
      (finrank k (W ⧸ forced s.p s.T)) s.floorRank r := by
  let : Finite (ker s.fixed ⧸ ker s.p) := Finite.of_surjective _ (ker s.p).mkQ_surjective
  let : Finite (W ⧸ forced s.p s.T) := Finite.of_surjective _ (forced s.p s.T).mkQ_surjective
  let := finite_maps k (Gauge k I) W
  unfold test
  simp_rw [s.rank_offset]
  rw [quotient_event M b D e w s h (fun f => finrank k (range f) + s.floorRank = r),
    fiber_all _ _ (raw_fiber M b D e w h),cancel_fiber _ _ _ (pow_pos Nat.card_pos _),
    all_card s.p s.T,cancel_fiber _ _ _ Nat.card_pos,
    shifted_count,uniform_map_count,Nat.cast_pow,probability]

end Inert
end Nilsson
end
