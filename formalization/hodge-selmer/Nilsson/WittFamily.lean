module

public import Nilsson.WittElimination
public import Nilsson.WittEvaluation

/-!
The Witt formula of §6, uniform in the bit parameter and on the
entire moving radical. The only parameter dependence assumption on
the family of cochain operators is the twisting sign decomposition.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian

open Obstruction Weighted MvPolynomial Selmer

attribute [local instance] Fiber.g Fiber.r Fiber.c

variable {B I J X Y : Type} [Fintype B] [DecidableEq B] [Fintype I] [LinearOrder I]
  [Fintype J] [AddCommGroup X] [AddCommGroup Y]

/-- Simultaneous fixed-coordinate elimination and fixed integral test.
The fiber groups and bases may vary with the bit assignment. -/
structure WittData (Z : Bits B → Fiber I 2) (J X Y : Type)
    [Fintype J] [AddCommGroup X] [AddCommGroup Y] where
  op : Bits B → X →+ Y
  σ : J → Bits B →ₗ[F] F
  H : J → X →+ Y
  signed : Signed op σ H
  inv : Y →+ X
  V : AddSubgroup X
  left : ∀ x ∈ V, inv (op 0 x) = x
  lift : I → Bits B → X
  fixed : ∀ i s, lift i s - lift i 0 ∈ V
  out : ∀ i s, inv (op s (lift i s)) = 0
  τ : I → Y →+ R 3
  test : ∀ i k s, τ k (op s (lift i s)) =
    (Z s).S.Φ ((Z s).S.A (Pi.single i 1)) k

variable {Z : Bits B → Fiber I 2} (P : WittData Z J X Y)

omit [Fintype I] in
include P in
theorem WittData.weighted (i k : I) :
    Good (fun s => (↑(2 * (Z s).S.M k i) : R 3)) := by
  convert P.signed.eliminated_good P.inv P.V P.left (P.lift i) (P.fixed i) (P.out i)
    3 (P.τ k) using 1
  funext s
  rw [P.test,(Z s).S.matrix]

include P in
omit [Fintype I] in
theorem WittData.affine (i k : I) (s : Bits B) :
    (Z s).S.firstBit i k =
      (Z 0).S.firstBit i k + firstChange (fun t => (Z t).S.M k i) s :=
  affine_first _ (P.weighted i k) s

def radicalAt (S : Fiber I 2) (x : I → F) : Prop :=
  ∀ y, Data.evaluateMatrix S.S.firstBit x y = 0

def quadraticAt (Q : I → I → MvPolynomial B ℤ) (s : Bits B) :=
  fun i k => (↑(eval (liftBits s) (Q i k)) : F)

include P in
theorem witt_formula :
    ∃ Q : I → I → MvPolynomial B ℤ, (∀ i k, (Q i k).totalDegree ≤ 2) ∧
    ∀ (s : Bits B) (x y : I → F), radicalAt (Z s) x → radicalAt (Z s) y →
      (∃ u, (2 : ℕ) • u = (Z s).S.base x) ∧
      2 ∣ (Z s).S.numerator x y ∧
      ∀ u, (2 : ℕ) • u = (Z s).S.base x →
        (Z s).S.pair u ((Z s).S.base y) =
          (Z s).S.bit (↑((Z s).S.numerator x y / 2) +
            Data.evaluateMatrix (quadraticAt Q s) x y) := by
  choose Q hQ he using fun i k => next_quadratic _ (P.weighted i k)
  refine ⟨Q,hQ,?_⟩
  intro s x y hx hy
  obtain ⟨u,hu⟩ := ((Z s).S.radical_iff x).mp hx
  obtain ⟨v,hv⟩ := ((Z s).S.radical_iff y).mp hy
  refine ⟨⟨u,hu⟩,((Z s).S.second_formula x y u v hu hv).1,fun t ht => ?_⟩
  have h : (Z s).S.upperBit = quadraticAt Q s := funext fun i => funext fun k => he i k s
  rw [← h]
  exact ((Z s).S.second_formula x y t v ht hv).2


theorem first_alternating (S : Fiber I 2) (x : I → F) :
    Data.evaluateMatrix S.S.firstBit x x = 0 := by
  apply S.S.faithful
  rw [← S.S.pair_first,S.S.alt,map_zero]

theorem radical_pairing (S : Fiber I 2) (x : I → F) :
    radicalAt S x ↔ ∀ y, S.S.pair (S.S.base x) (S.S.base y) = 0 := by
  unfold radicalAt
  apply forall_congr'
  intro y
  rw [S.S.pair_first,← map_zero S.S.bit,S.S.faithful.eq_iff]

end Nilsson.Hessian
