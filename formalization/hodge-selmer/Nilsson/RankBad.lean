module

public import Nilsson.RankResidual
public import Nilsson.RankContraction
public import Nilsson.RankStringPower
public import Mathlib.Data.Rat.Cast.Order

/-! Construction of the signed numerical obstruction on the first primitive
degree for which the algebraic operators do not contain the identity. -/
@[expose] public section
noncomputable section
namespace Nilsson.CycleRank
open Module LinearMap

variable {F k V E Z : Type*} [Field F] [Field k] [CharZero k] [Algebra F k]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [Module F V] [IsScalarTower F k V]
  [AddCommGroup E] [Module k E]
  {J : Actions F k V} {P : Pairing k V}

/-- Geometric inputs for the single primitive degree. Z indexes all the
complementary cycle tests. The low and high classes are the lower and upper
external products under the Künneth identification. -/
structure Square (J : Actions F k V) (P : Pairing k V) (E Z : Type*)
    [AddCommGroup E] [Module k E] (d : ℕ) extends TensorTest P E where
  L : End k E
  R : End k E
  comm : Commute L R
  first : ∀ a, (L^(d+1)) (low a) = 0
  second : ∀ a, (R^(d+1)) (low a) = 0
  raise : ∀ a, (L^d * R^d) (low a) = high a
  piece : Submodule k E
  degree_low : ∀ a, low a ∈ piece
  algebraic : AddSubgroup E
  identity : high 1 ∈ algebraic
  actions : ∀ a ∈ J, high a ∈ algebraic
  intersection : Z → E →ₗ[k] k
  test_op : Z → End k V
  test_mem : ∀ z, test_op z ∈ J
  coefficient : Z → k
  trace_formula : ∀ z a, intersection z (high a) =
      coefficient z * trace k V (test_op z * a)

namespace Square
variable {d : ℕ} (S : Square J P E Z d)

def H := S.L + S.R
def inverseClass (q : End k V) := ((2*d).choose d : k)⁻¹ • S.low q

omit [CharZero k] [FiniteDimensional k V] in
theorem top (q : End k V) : S.H (S.high q) = 0 := by
  rw [← S.raise]
  exact square_top S.comm (S.first q) (S.second q)

omit [FiniteDimensional k V] in
theorem power (q : End k V) : (S.H^(2*d)) (S.inverseClass q) = S.high q := by
  have hc : ((2*d).choose d : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : d ≤ 2*d)).ne'
  rw [inverseClass,map_smul,H,square_power S.comm (S.first q) (S.second q),S.raise,
    inv_smul_smul₀ hc]

omit [CharZero k] in
theorem signed {p : End k V} (hp : Residual P J p) (hσ : P.σ * P.σ = 1) :
    P.σ * S.degree (S.inverseClass (1-p)) (S.high (1-p)) =
      (defect J : k) / ((2*d).choose d : k) := by
  have h : P.adj (1-p) = 1-p := by rw [map_sub,P.adj_one,hp.adj]
  rw [inverseClass,map_smul,LinearMap.smul_apply,smul_eq_mul,
    S.toTensorTest.square P _ h (compl_idem hp.idem),hp.dim,div_eq_mul_inv]
  calc
    _ = (P.σ * P.σ) * ((defect J : k) * ((2*d).choose d : k)⁻¹) := by ac_rfl
    _ = _ := by rw [hσ,one_mul]

/-- The nonzero signed class together with a preimage in the correct
degree. Neither numerical triviality nor positivity is an input. -/
theorem bad [CharZero F] (ht : Traced J) (h : StableAdjoint P J) (hn : (1 : End k V) ∉ J)
    (hσ : P.σ * P.σ = 1) :
    ∃ (α x : E), α ≠ 0 ∧ α ∈ S.algebraic ∧ (∀ z, S.intersection z α = 0) ∧ S.H α = 0 ∧
      x ∈ S.piece ∧ (S.H^(2*d)) x = α ∧
      P.σ * S.degree x α = (defect J : k) / ((2*d).choose d : k) ∧
      0 < (defect J : ℚ) / ((2*d).choose d : ℚ) := by
  obtain ⟨p,hp⟩ := residual P ht h
  refine ⟨S.high (1-p),S.inverseClass (1-p),?_,?_,?_,S.top _,?_,S.power _,S.signed hp hσ,?_⟩
  · intro he
    have hz := S.signed hp hσ
    rw [he,map_zero,mul_zero] at hz
    exact div_ne_zero (Nat.cast_ne_zero.mpr (mt (zero_iff ht).mp hn))
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : d ≤ 2*d)).ne') hz.symm
  · rw [map_sub]
    exact S.algebraic.sub_mem S.identity (S.actions _ hp.mem)
  · intro z
    rw [S.trace_formula,hp.test _ (S.test_mem z),mul_zero]
  · exact S.piece.smul_mem _ (S.degree_low _)
  exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt (zero_iff ht).mp hn)))
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))

end Square
end Nilsson.CycleRank
