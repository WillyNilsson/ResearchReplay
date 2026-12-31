module

public import Nilsson.RecognitionExponent
public import Nilsson.RecognitionCoordinates
public import Mathlib.RingTheory.MvPolynomial.Basic

/-! A slot-symmetric sequence of matrices gives a well-defined linear
functional on all polynomials in the entries. -/
@[expose] public section
noncomputable section
namespace Nilsson.Recognition
open Module Matrix

variable {I K A B : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]
open MvPolynomial

variable [Fintype I]

theorem enumerate (d : (I × I) →₀ ℕ) :
    ∃ n : ℕ, ∃ i j : Word I n, degree i j = d := by
  classical
  let e := (Fintype.equivFin (Σ x, Fin (d x))).symm
  refine ⟨_,fun k => (e k).1.1,fun k => (e k).1.2,?_⟩
  ext x
  rw [degree,Finsupp.finsetSum_apply]
  change ∑ k, Finsupp.single (e k).1 1 x = d x
  rw [Equiv.sum_comp e (fun t => Finsupp.single t.1 1 x),Fintype.sum_sigma]
  simp [Finsupp.single_apply]

abbrev System (K I : Type*) := ∀ n : ℕ, Matrix (Word I n) (Word I n) K

def Symmetric (P : System K I) : Prop :=
  ∀ n, ∀ e : Equiv.Perm (Fin n), ∀ i j, P n (i ∘ e) (j ∘ e) = P n i j

def compatibleValue (P : System K I) (d : (I × I) →₀ ℕ) (c : K) : Prop :=
  ∀ n, ∀ i j : Word I n, degree i j = d → P n i j = c

omit [Field K] in
theorem value_exists (P : System K I) (hs : Symmetric P) (d : (I × I) →₀ ℕ) :
    ∃ c, compatibleValue P d c := by
  obtain ⟨m,a,b,rfl⟩ := enumerate d
  refine ⟨P m a b,?_⟩
  intro n i j he
  have hn := match_word i j a b he
  subst n
  obtain ⟨e,rfl,rfl⟩ := match_labels i j a b he
  exact hs m e a b

def average (P : System K I) (hs : Symmetric P) : Poly K I →ₗ[K] K :=
  (basisMonomials (I × I) K).constr K (fun d => Classical.choose (value_exists P hs d))

omit [Fintype I] in
theorem generic_entry (n : ℕ) (i j : Word I n) :
    power (generic (K:=K)) n i j = basisMonomials (I × I) K (degree i j) := by
  rw [power_apply,degree,coe_basisMonomials]
  dsimp only
  rw [monomial_sum_one]
  rfl

theorem average_entry (P : System K I) (hs : Symmetric P) (n : ℕ) (i j : Word I n) :
    average P hs (power generic n i j) = P n i j := by
  rw [generic_entry,average,Basis.constr_basis]
  exact ((Classical.choose_spec (value_exists P hs _)) n i j rfl).symm

end Nilsson.Recognition

