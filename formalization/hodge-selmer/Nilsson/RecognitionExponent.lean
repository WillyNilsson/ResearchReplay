module

public import Nilsson.RecognitionPower
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Fintype.EquivFin

/-! The exponent of a matrix monomial records its list of entry
indices up to simultaneous slot permutation. -/
@[expose] public section
noncomputable section
namespace Nilsson.Recognition
open Module Matrix

variable {I K A B : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]
variable {n m : ℕ}

def labels (i j : Word I n) (k : Fin n) : I × I := (i k,j k)

def degree (i j : Word I n) : (I × I) →₀ ℕ :=
  ∑ k, Finsupp.single (labels i j k) 1

theorem fiber_card (i j : Word I n) [DecidableEq I] (x : I × I) :
    Fintype.card {k // labels i j k = x} = degree i j x := by
  rw [Fintype.card_subtype,degree,Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply,Finset.sum_boole,Nat.cast_id]

theorem match_labels (i j : Word I n) (a b : Word I m)
    (h : degree i j = degree a b) :
    ∃ e : Fin n ≃ Fin m, i = a ∘ e ∧ j = b ∘ e := by
  classical
  have hc (x : I × I) :
      Fintype.card {k // labels i j k = x} = Fintype.card {k // labels a b k = x} := by
    rw [fiber_card,fiber_card,h]
  let e := (Equiv.sigmaFiberEquiv (labels i j)).symm.trans
    ((Equiv.sigmaCongrRight (fun x => Fintype.equivOfCardEq (hc x))).trans
      (Equiv.sigmaFiberEquiv (labels a b)))
  have he (k) : labels a b (e k) = labels i j k :=
    (Fintype.equivOfCardEq (hc (labels i j k)) ⟨k,rfl⟩).property
  exact ⟨e,funext (fun k => congrArg Prod.fst (he k).symm),
    funext (fun k => congrArg Prod.snd (he k).symm)⟩

theorem match_word (i j : Word I n) (a b : Word I m)
    (h : degree i j = degree a b) : n = m := by
  obtain ⟨e,_⟩ := match_labels i j a b h
  simpa only [Fintype.card_fin] using Fintype.card_congr e

end Nilsson.Recognition

