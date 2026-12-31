module

public import Nilsson.MotivePolynomial

/-! The distinguished-representative strengthening of Theorem main (b).
Numerical equivalence is modeled separately from Hodge realization. -/
@[expose] public section
noncomputable section
namespace Nilsson.Motive
open CategoryTheory Polynomial

variable {C D R V : Type*} [Category C] [Category D] [Category R] [Category V]
    [Preadditive C] [Preadditive D] [Preadditive R]
    [Linear ℚ C] [Linear ℚ R]
    {H : C ⥤ D} [H.Additive] [H.Full] {Q : D ⥤ R} [Q.Additive]
    {M : C} {L : ℕ → C} {r : ℕ} {U : C → Prop}

/-- Input from distinguished cycles, restricted to the objects needed for
the factorization. V is the target of numerical realization. -/
structure Distinguished (H : C ⥤ D) (A : C ⥤ V) (M : C) (U : C → Prop) where
  good : ∀ {P N : C}, (P ⟶ N) → Prop
  diagonal : good (𝟙 M)
  add : ∀ {f g : M ⟶ M}, good f → good g → good (f+g)
  scale : ∀ {f : M ⟶ M}, good f → ∀ a : ℚ, good (a • f)
  comp : ∀ {P : C} {f : M ⟶ P} {g : P ⟶ M}, good f → good g → good (f ≫ g)
  into : ∀ P, U P → ∀ f : M ⟶ P, ∃ f', good f' ∧ A.map f' = A.map f
  out : ∀ P, U P → ∀ f : P ⟶ M, ∃ f', good f' ∧ A.map f' = A.map f
  unique : ∀ {f g : M ⟶ M}, good f → good g → A.map f = A.map g → f = g
  numerical : ∀ {f g : M ⟶ M}, H.map f = H.map g → A.map f = A.map g

variable {A : C ⥤ V} (S : Distinguished H A M U)

omit [H.Additive] [H.Full] [Preadditive D] in
theorem Distinguished.powers {x : End M} (h : S.good x.asHom) (n : ℕ) :
    S.good (x^n).asHom := by
  induction n with
  | zero => rw [pow_zero]; exact S.diagonal
  | succ n ih => rw [pow_succ,End.mul_asHom]; exact S.comp h ih

omit [H.Additive] [H.Full] [Preadditive D] in
theorem Distinguished.eval {x : End M} (h : S.good x.asHom) (p : ℚ[X]) :
    S.good (aeval x p).asHom := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,End.add_asHom]; exact S.add hp hq
  | monomial n a =>
    rw [aeval_monomial,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,End.smul_asHom]
    exact S.scale (S.powers h n) a

omit [Q.Additive] [Linear ℚ R] in
theorem Distinguished.factor (T : Cut H Q U) {f : M ⟶ M} (hf : S.good f)
    (hz : RowsZero H Q f) : Through U f := by
  obtain ⟨I⟩ := T.images f
  obtain ⟨g,n,⟨P,hP,a,b,rfl⟩,hn,rfl⟩ := (ideals H Q U T.realize T.kill f I).mp hz
  obtain ⟨a',ha,ea⟩ := S.into P hP a
  obtain ⟨b',hb,eb⟩ := S.out P hP b
  refine ⟨P,hP,a',b',S.unique (S.comp ha hb) hf ?_⟩
  have he : A.map (a ≫ b) = A.map (a ≫ b + n) :=
    S.numerical (by rw [H.map_add,hn,add_zero])
  rw [← he,A.map_comp,A.map_comp,ea,eb]

theorem Distinguished.polynomial (T : Cut H Q U) (neg : Negative U L r)
    {x : End M} (hx : S.good x.asHom) (p : ℚ[X])
    (hz : aeval (action (H ⋙ Q) M x) p = 0) : aeval (chow L r x) p = 0 := by
  rw [← polynomial_map] at hz
  rw [← chow_polynomial,chow_zero]
  exact through_vanishes _ neg (S.factor T (S.eval hx p) ((rows_iff H Q _).mpr hz))

end Nilsson.Motive
