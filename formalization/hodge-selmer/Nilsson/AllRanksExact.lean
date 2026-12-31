module

public import Nilsson.AllRanksFactors

/-!
# Exact rank law over any finite field

The product of two full-rank counts is the count of maps of
the prescribed rank times |GL_r|. The quotient formula is an
equality of natural numbers for all r, even outside the support.
-/

@[expose] public section
noncomputable section

namespace Nilsson.AllRanks
open LinearMap Module Finset

def count (q m n r : ℕ) := ways q m r * ways q n r / ways q r r

variable (k V W : Type*) [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

theorem finite_maps [Finite V] [Finite W] : Finite (V →ₗ[k] W) :=
  Finite.of_injective (fun f : V →ₗ[k] W => ⇑f) DFunLike.coe_injective

variable [Finite k] [Finite V] [Finite W]

theorem iso_count (h : finrank k V = finrank k W) :
    Nat.card (V ≃ₗ[k] W) = ways (Nat.card k) (finrank k V) (finrank k V) := by
  rw [Nat.card_congr (isoInjections h),injections_count, ← h]

theorem automorphism_count (r : ℕ) :
    Nat.card ((Fin r → k) ≃ₗ[k] (Fin r → k)) = ways (Nat.card k) r r := by
  rw [iso_count k _ _ rfl,finrank_pi,Fintype.card_fin]

theorem ways_pos (r : ℕ) : 0 < ways (Nat.card k) r r := by
  rw [← automorphism_count k]
  let : Finite ((Fin r → k) ≃ₗ[k] (Fin r → k)) :=
    Finite.of_injective (fun f : (Fin r → k) ≃ₗ[k] (Fin r → k) => ⇑f) DFunLike.coe_injective
  let : Nonempty ((Fin r → k) ≃ₗ[k] (Fin r → k)) := ⟨LinearEquiv.refl _ _⟩
  exact Nat.card_pos

theorem factored_count (E : Type*) [AddCommGroup E] [Module k E] [Finite E] :
    Nat.card (Stratum k V W (finrank k E)) *
      ways (Nat.card k) (finrank k E) (finrank k E) =
      ways (Nat.card k) (finrank k V) (finrank k E) *
        ways (Nat.card k) (finrank k W) (finrank k E) := by
  let := finite_maps k V W
  let := finite_maps k V E
  let := finite_maps k E W
  let := Fintype.ofFinite (Stratum k V W (finrank k E))
  let p : Surjections k V E × Injections k E W → Stratum k V W (finrank k E) := compose
  have he (f : Stratum k V W (finrank k E)) :
      Nat.card {z // p z = f} = ways (Nat.card k) (finrank k E) (finrank k E) := by
    rw [← iso_count k E (range f.val) f.property.symm]
    exact Nat.card_congr (factorEquiv f).symm
  rw [← surjections_count k V E, ← injections_count k E W, ← Nat.card_prod,
    ← Nat.card_congr (Equiv.sigmaFiberEquiv p), Nat.card_sigma]
  simp_rw [he]
  rw [sum_const,card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

/-- Every rank r, with a cross-multiplied identity witnessing exact division. -/
theorem rank_times_gl (r : ℕ) :
    Nat.card (Stratum k V W r) * ways (Nat.card k) r r =
      ways (Nat.card k) (finrank k V) r * ways (Nat.card k) (finrank k W) r := by
  simpa only [finrank_pi,Fintype.card_fin] using factored_count k V W (Fin r → k)

/-- Full probability mass function numerator for uniform maps. The total
number of maps is q^(mn) by uniform_map_count. -/
theorem rank_count (r : ℕ) :
    Nat.card {f : V →ₗ[k] W // finrank k (range f) = r} =
      count (Nat.card k) (finrank k V) (finrank k W) r := by
  rw [count,← rank_times_gl k V W r, Nat.mul_div_cancel _ (ways_pos k r)]

end Nilsson.AllRanks
end
