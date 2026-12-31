module

public import Nilsson.MotiveChow

/-! Nilpotence in the two representations, for arbitrary rational
polynomials, with quantitative exponent transfer. -/
@[expose] public section
noncomputable section
namespace Nilsson.Motive
open CategoryTheory Polynomial

variable {C D R : Type*} [Category C] [Category D] [Category R]
    [Preadditive C] [Preadditive D] [Preadditive R]
    [Linear ℚ C] [Linear ℚ R]
    (H : C ⥤ D) [H.Additive] [H.Full] (Q : D ⥤ R) [Q.Additive]
    {M : C} {L : ℕ → C} {B : ℕ → C → Prop} {r : ℕ} {U : C → Prop}

omit [Linear ℚ C] [Linear ℚ R] [H.Full] in
theorem rows_iff (x : End M) : RowsZero H Q x.asHom ↔ action (H ⋙ Q) M x = 0 :=
  ⟨fun h => End.ext h,fun h => congrArg End.asHom h⟩

omit [H.Full] in
theorem polynomial_map (x : End M) (p : ℚ[X]) :
    action (H ⋙ Q) M (aeval x p) = aeval (action (H ⋙ Q) M x) p :=
  (aeval_algHom_apply (action (H ⋙ Q) M).toRatAlgHom x p).symm

variable {H Q}

omit [Linear ℚ R] in
theorem Cut.to_rows (T : Cut H Q U) (row : ℕ → D ⥤ R)
    (simple : RealizesSimple H Q row r B) (points : Points H row L B)
    (x : End M) (h : chow L r x = 0) : action (H ⋙ Q) M x = 0 := by
  obtain ⟨I⟩ := T.images x.asHom
  exact (rows_iff H Q x).mp (detect H Q row simple points _ I ((chow_zero L r x).mp h))

omit [Linear ℚ R] in
theorem Cut.to_chow {k : ℕ} (T : Cut H Q U) (neg : Negative U L r)
    (bound : Bound H M k) (x : End M) (h : action (H ⋙ Q) M x = 0) :
    (chow L r x)^k = 0 := by
  have he := T.power bound (List.replicate k x) (List.length_replicate ..)
    (fun f hf => (rows_iff H Q f).mpr (by rw [List.eq_of_mem_replicate hf,h]))
  rw [List.prod_replicate] at he
  rw [← chow_pow,chow_zero]
  exact through_vanishes _ neg he

/-- Theorem main (b), including the exact vanishing implication. If the
row action of the polynomial has exponent n then nk works on Chow groups. -/
theorem Cut.polynomial {k : ℕ} (T : Cut H Q U) (neg : Negative U L r)
    (bound : Bound H M k) (row : ℕ → D ⥤ R)
    (simple : RealizesSimple H Q row r B) (points : Points H row L B)
    (x : End M) (p : ℚ[X]) :
    (IsNilpotent (aeval (chow L r x) p) ↔ IsNilpotent (aeval (action (H ⋙ Q) M x) p)) ∧
    (∀ n : ℕ, (aeval (chow L r x) p)^n = 0 → (aeval (action (H ⋙ Q) M x) p)^n = 0) ∧
    (∀ n : ℕ, (aeval (action (H ⋙ Q) M x) p)^n = 0 → (aeval (chow L r x) p)^(n*k) = 0) := by
  rw [← chow_polynomial,← polynomial_map]
  have h₁ (n : ℕ) (h : (chow L r (aeval x p))^n = 0) :
      (action (H ⋙ Q) M (aeval x p))^n = 0 := by
    rw [← map_pow]
    exact T.to_rows row simple points _ (by rw [chow_pow,h])
  have h₂ (n : ℕ) (h : (action (H ⋙ Q) M (aeval x p))^n = 0) :
      (chow L r (aeval x p))^(n*k) = 0 := by
    rw [pow_mul,← chow_pow]
    exact T.to_chow neg bound _ (by rw [map_pow,h])
  exact ⟨⟨fun ⟨n,h⟩ => ⟨n,h₁ n h⟩,fun ⟨n,h⟩ => ⟨n*k,h₂ n h⟩⟩,h₁,h₂⟩

end Nilsson.Motive
