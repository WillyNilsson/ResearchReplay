import Scale.AllScales
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! No positive-power lower bound at any fixed scale. -/
namespace Scale

private theorem square_bound {m : ℕ} (hm : 4 ≤ m) : m^2 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ 2 m]
    nlinarith

theorem subpower_nat {L : ℕ} (hL : 0 < L) (a b : ℕ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ q : ℕ, 0 < q ∧ b*q^a ≤ k ∧
      Periodic k L q (diameter k L) (period k L) := by
  let B := b+density L*(2*L+1)*a
  let N := B+4
  refine ⟨2^(2^N),?_⟩
  intro k hk
  have ex : ∃ n : ℕ, k < 2^(2^n) :=
    ⟨k, Nat.lt_two_pow_self.trans Nat.lt_two_pow_self⟩
  let n := Nat.find ex
  have hn : k < 2^(2^n) := Nat.find_spec ex
  have hN : N < n := by
    by_contra! h
    exact (Nat.not_lt.mpr ((Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) h)).trans hk)) hn
  let m := n-1
  have en : n=m+1 := by unfold m; omega
  have hm : 4 ≤ m := by unfold N at hN; omega
  have hB : B ≤ m := by unfold N at hN; omega
  have hl : 2^(2^m) ≤ k := Nat.le_of_not_gt (Nat.find_min ex (show m < n by omega))
  let p := density L * ((m+1)*L + 1)
  have he : b + p*a ≤ 2^m := by
    calc
      _ ≤ m*B := by
        unfold p B
        nlinarith only [Nat.mul_le_mul_right b (show 1 ≤ m by omega),
          Nat.mul_le_mul_right (density L * (L+1) * a) (show 1 ≤ m by omega)]
      _ ≤ m^2 := by rw [pow_two]; exact Nat.mul_le_mul_left m hB
      _ ≤ 2^m := square_bound hm
  rw [en] at hn
  refine ⟨2^p,Nat.pow_pos (by decide),?_,all_scales hL hn⟩
  calc
    _ ≤ 2^b * (2^p)^a := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2^(b+p*a) := by rw [pow_add,pow_mul 2 p a]
    _ ≤ 2^(2^m) := Nat.pow_le_pow_right (by decide) he
    _ ≤ k := hl

theorem subpower {L : ℕ} (hL : 0 < L) {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ q : ℕ, (q : ℝ) < c*(k:ℝ)^α ∧
      Periodic k L q (diameter k L) (period k L) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/α)
  obtain ⟨r,hr⟩ := exists_nat_gt (1/c)
  have ha := (div_lt_iff₀ hα).mp hn
  have hb := (div_lt_iff₀ hc).mp hr
  have hn' : 0 < n := by
    have := (div_pos one_pos hα).trans hn
    exact_mod_cast this
  obtain ⟨K,hK⟩ := subpower_nat hL n (r^n)
  refine ⟨K+1,?_⟩
  intro k hk
  obtain ⟨q,hq,hbq,hc'⟩ := hK k (by omega)
  refine ⟨q,?_,hc'⟩
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hk₀ : (0:ℝ) ≤ k := by positivity
  have ht : (k : ℝ) ≤ ((k:ℝ)^α)^n := by
    have h := Real.rpow_le_rpow_of_exponent_le hk' (show (1:ℝ) ≤ α*n by linarith)
    rwa [Real.rpow_one,Real.rpow_mul_natCast hk₀] at h
  have hg : ((r:ℝ)*q)^n ≤ (k:ℝ) := by
    rw [mul_pow]; exact_mod_cast hbq
  have hd := le_of_pow_le_pow_left₀ hn'.ne' (Real.rpow_nonneg hk₀ α) (hg.trans ht)
  nlinarith only [mul_lt_mul_of_pos_right hb (show (0:ℝ) < q by exact_mod_cast hq),
    mul_le_mul_of_nonneg_left hd hc.le]

end Scale
