module

public import Nilsson.AffineDirections
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
The integral span of boundaries of arbitrary direction segments equals
that of the short direction list. In particular any one segment can be
replaced by finitely many signed axial or two-coordinate segments with
the very same boundary in the free group of tangent-valued vertices.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine.Edge

variable {I S B : Type*} [DecidableEq I] [Fintype I] [AddCommGroup S] [AddCommGroup B]

inductive Short (I S : Type*) where
  | axis (p : I → S) (a : S) (i : I)
  | pair (p : I → S) (a : S) (i j : I) (h : i ≠ j)

def shortBoundary (F : Family I S B) : Short I S → B
  | .axis p a i => F i (p + unit i a) - F i p
  | .pair p a i j _ => (F i (p + (unit i a + unit j a)) + F j (p + (unit i a + unit j a))) -
      (F i p + F j p)

def longBoundary (F : Family I S B) (p : I → S) (a : S) (d : I → ℤ) :=
  symbol F (p + fun i => d i • a) d - symbol F p d

def shortRelations (F : Family I S B) :=
  Submodule.span ℤ (Set.range (shortBoundary F))

def longRelations (F : Family I S B) :=
  Submodule.span ℤ {x | ∃ p a d, longBoundary F p a d = x}

omit [Fintype I] in
theorem quotient_relations (F : Family I S B) :
    Relations (fun i p => (shortRelations F).mkQ (F i p)) := by
  constructor
  · intro i p a
    apply (Submodule.Quotient.eq _).mpr
    exact Submodule.subset_span ⟨Short.axis p a i,rfl⟩
  intro i j h p a
  rw [← map_add,← map_add]
  apply (Submodule.Quotient.eq _).mpr
  exact Submodule.subset_span ⟨Short.pair p a i j h,rfl⟩

omit [DecidableEq I] [AddCommGroup S] in
theorem map_symbol {M : Type*} [AddCommGroup M] (q : B →ₗ[ℤ] M)
    (F : Family I S B) (p : I → S) (d : I → ℤ) :
    q (symbol F p d) = symbol (fun i x => q (F i x)) p d := by
  simp only [symbol,map_sum,map_smul]

omit [DecidableEq I] in
theorem quotient_all (F : Family I S B) (p : I → S) (a : S) (d : I → ℤ) :
    symbol (fun i x => (longRelations F).mkQ (F i x)) (p + fun i => d i • a) d =
      symbol (fun i x => (longRelations F).mkQ (F i x)) p d := by
  rw [← map_symbol,← map_symbol]
  exact (Submodule.Quotient.eq _).mpr (Submodule.subset_span ⟨p,a,d,rfl⟩)

variable [Module ℚ S]

theorem long_mem_short (F : Family I S B) (p : I → S) (a : S) (d : I → ℤ) :
    longBoundary F p a d ∈ shortRelations F := by
  have he := (quotient_relations F).all_directions p a d
  rw [← map_symbol,← map_symbol] at he
  exact (Submodule.Quotient.eq _).mp he

theorem finite_presentation_step (F : Family I S B) : shortRelations F = longRelations F := by
  apply le_antisymm
  · rw [shortRelations,Submodule.span_le]
    have h := (directions_iff _).mpr (quotient_all F)
    rintro _ ⟨c,rfl⟩
    cases c with
    | axis p a i => exact (Submodule.Quotient.eq _).mp (h.axial i p a)
    | pair p a i j hij =>
      have he := h.pair i j hij p a
      rw [← map_add,← map_add] at he
      exact (Submodule.Quotient.eq _).mp he
  rw [longRelations,Submodule.span_le]
  rintro _ ⟨p,a,d,rfl⟩
  exact long_mem_short _ _ _ _

abbrev Vertices (I S : Type*) := ((I → S) × I) →₀ ℤ

def basisVertex (I S : Type*) : Family I S (Vertices I S) :=
  fun i p => Finsupp.single (p,i) 1

/-- Finite signed replacement, with equality at every location and
in every tangent component. The vertices remain in the original S. -/
theorem finite_replacement (p : I → S) (a : S) (d : I → ℤ) :
    ∃ c : Short I S →₀ ℤ,
      (c.sum fun e z => z • shortBoundary (basisVertex I S) e) =
        longBoundary (basisVertex I S) p a d :=
  Finsupp.mem_span_range_iff_exists_finsupp.mp (long_mem_short _ _ _ _)

end Nilsson.Affine.Edge
