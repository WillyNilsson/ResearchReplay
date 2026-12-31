module

public import Nilsson.AllRanksLaw
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Transferring independent-kernel moments to the constrained experiments

The kernel dimension above the deterministic common kernel has all
the frame moments of the quotient map. In particular these formulas
also apply when the forced block cannot reach the naive capacity.
-/

@[expose] public section
noncomputable section

namespace Nilsson
open Module LinearMap Matrix Finset
open scoped Classical

namespace AllRanks

variable {Ω : Type*} [Fintype Ω] {q m n off c : ℕ}
    (R : Ω → ℕ) (hR : ∀ x, off ≤ R x ∧ R x ≤ min m n + off)
    (hC : ∀ r, Nat.card {x // R x = r} = shifted q m n off r * c)

include hR hC in
theorem weighted (w : ℕ → ℕ) :
    (∑ x, w (m+off-R x)) =
      (∑ r ∈ Finset.range (min m n + 1), count q m n r * w (m-r)) * c := by
  let f (x : Ω) := R x - off
  have hh (x : Ω) (_ : x ∈ univ) : f x ∈ Finset.range (min m n + 1) := by
    obtain ⟨hl,hu⟩ := hR x
    rw [mem_range]
    unfold f
    omega
  rw [← sum_fiberwise_of_maps_to hh, sum_mul]
  apply sum_congr rfl
  intro r _
  have hx (x : Ω) : f x = r ↔ R x = r + off := by
    have := (hR x).1
    unfold f
    omega
  have hc : (univ.filter (fun x => f x = r)).card = count q m n r * c := by
    have he := hC (r+off)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,shifted,ite_eq_left (Nat.le_add_left _ _),
      Nat.add_sub_cancel] at he
    simp_rw [hx]
    exact he
  have hw (x : Ω) (h : x ∈ univ.filter (fun x => f x = r)) :
      w (m+off-R x) = w (m-r) := by
    rw [(hx _).mp (mem_filter.mp h).2,Nat.add_sub_add_right]
  rw [sum_congr rfl hw,sum_const,smul_eq_mul,hc,mul_right_comm]

theorem transferred (k : Type*) [Field k] [Finite k] (R : Ω → ℕ)
    (hR : ∀ x, off ≤ R x ∧ R x ≤ min m n + off)
    (hC : ∀ r, Nat.card {x // R x = r} = shifted (Nat.card k) m n off r * c) (d : ℕ) :
    (∑ x, ways (Nat.card k) (m+off-R x) d) * Nat.card k ^ (d*n) =
      Fintype.card Ω * ways (Nat.card k) m d := by
  have he : Fintype.card Ω = Nat.card k ^ (m*n) * c := by
    simpa [normalized k] using weighted R hR hC (fun _ => 1)
  have H := rank_moment k (Fin m → k) (Fin n → k) d
  simp only [finrank_pi,Fintype.card_fin] at H
  rw [weighted R hR hC (fun i => ways (Nat.card k) i d),mul_right_comm _ c,H,he,mul_right_comm _ c]

end AllRanks

open AllRanks
variable {k V A W : Type*} [Field k] [Finite k]
  [AddCommGroup V] [Module k V] [Finite V] [AddCommGroup A] [Module k A]
  [AddCommGroup W] [Module k W] [Finite W]

namespace Defect

omit [Finite k] [Finite W] in
theorem residual_nullity (p : V →ₗ[k] A) (T : V →ₗ[k] W) (u : A →ₗ[k] W) :
    finrank k (ker (T + u.comp p)) - finrank k (common p T) =
      finrank k (V ⧸ ker p) + finrank k (forced p T) - finrank k (LinearMap.range (T + u.comp p)) := by
  have h := (T + u.comp p).finrank_range_add_finrank_ker
  have hf := forced_dim p T
  have hp := (ker p).finrank_quotient_add_finrank
  omega

theorem kernel_moment [Finite A] [Fintype (A →ₗ[k] W)] (p : V →ₗ[k] A) (T : V →ₗ[k] W) (d : ℕ) :
    let m := finrank k (V ⧸ ker p)
    let n := finrank k (W ⧸ forced p T)
    (∑ u : A →ₗ[k] W, ways (Nat.card k)
      (finrank k (ker (T + u.comp p)) - finrank k (common p T)) d) *
      Nat.card k ^ (d*n) = Fintype.card (A →ₗ[k] W) * ways (Nat.card k) m d := by
  dsimp only
  simp_rw [residual_nullity]
  refine transferred k (fun u : A →ₗ[k] W => finrank k (LinearMap.range (T + u.comp p)))
    ?_ (all_ranks p T) d
  intro u
  rw [← capacity_eq]
  exact ⟨by rw [rank_formula]; omega,rank_le p T u⟩

end Defect

namespace Inert
variable {ι κ I ρ B : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  [Fintype I] [DecidableEq I] [AddCommGroup B] [Module k B]
  (M : Matrix ι κ k) (b : ι → k) (D : Finset κ)
  (e : ρ × I ≃ D) (w : (ρ → k) ≃ₗ[k] W) (s : System k I V B W)

theorem kernel_moment [Fintype (Solutions M b)] (h : SupportBound M D) (d : ℕ) :
    let m := finrank k (ker s.fixed ⧸ ker s.p)
    let n := finrank k (W ⧸ forced s.p s.T)
    (∑ x : Solutions M b, ways (Nat.card k)
      (finrank k (ker (test M b D e w s x)) - finrank k (Defect.common s.p s.T)) d) *
      Nat.card k ^ (d*n) = Fintype.card (Solutions M b) * ways (Nat.card k) m d := by
  have he (x : Solutions M b) :
      finrank k (ker (test M b D e w s x)) - finrank k (Defect.common s.p s.T) =
      finrank k (ker s.fixed ⧸ ker s.p) + s.floorRank -
        finrank k (LinearMap.range (test M b D e w s x)) := by
    rw [test,(s.afterFixed _).finrank_eq,Defect.residual_nullity,s.rank_stacked,System.floorRank]
    omega
  dsimp only
  simp_rw [he]
  refine transferred k (fun x : Solutions M b => finrank k (LinearMap.range (test M b D e w s x)))
    ?_ (fun r => (all_ranks M b D e w s h r).trans (mul_assoc _ _ _)) d
  intro x
  rw [← s.ceiling_eq]
  exact s.rank_interval _

end Inert
end Nilsson
end
