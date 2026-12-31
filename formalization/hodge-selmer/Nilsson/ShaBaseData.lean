module

public import Nilsson.ShaBaseKummer
public import Nilsson.ShaBaseBits

/-! Conditional downstream conclusion of thm:shabase. Group types may
vary with the twist, and neither of them is assumed finite. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase
open LinearMap Module Finset
open scoped Classical

variable {V G C H : Type*} [AddCommGroup V] [Module F V] [Finite V]
  [AddCommGroup G] [AddCommGroup C] [AddCommGroup H] {B : Pairing V}

namespace Lift
variable {R : Realization B G C} (L : Lift R H)

theorem rank_of_injective (h : Minimal B) (hi : Function.Injective L.quotient)
    (r : ℕ) (kummer : Nat.card (AddMonoidHom.ker L.fromBase) = 2^r) :
    r = finrank F V % 2 := by
  have he : AddMonoidHom.ker L.fromBase = AddMonoidHom.ker R.proj := by
    ext x
    rw [AddMonoidHom.mem_ker,AddMonoidHom.mem_ker,← L.commutes]
    exact ⟨fun h => by rw [h,map_zero],fun h => hi (h.trans (map_zero _).symm)⟩
  rw [he,R.projection_kernel_card h] at kummer
  exact Nat.pow_right_injective (by decide : 1 < 2) kummer.symm

theorem finite_entire [Finite H] (h : Minimal B)
    (divisible : ∀ t, L.quotient t = 0 → ∃ z, L.quotient z = 0 ∧ (2:ℕ) • z = t) :
    Nonempty (H ≃+ (Fin (finrank F V - finrank F V % 2) → F)) := by
  exact ⟨(AddEquiv.ofBijective L.quotient
    ⟨L.injective_finite divisible,L.onto h⟩).trans (R.identify h).some⟩

end Lift

/-- Arithmetic data for one selected twist. H models the entire
two-primary group of Sha and G its quotient by the divisible part. -/
structure Data (B : Pairing V) where
  G : Type
  C : Type
  H : Type
  [gg : AddCommGroup G]
  [gc : AddCommGroup C]
  [gh : AddCommGroup H]
  R : Realization B G C
  L : Lift R H
  divisible : ∀ t, L.quotient t = 0 → ∃ z, L.quotient z = 0 ∧ (2:ℕ) • z = t
  corank : ℕ
  mwRank : ℕ
  kummer : Nat.card V = 2^corank * Nat.card (Two G)
  mw : Nat.card (AddMonoidHom.ker L.fromBase) = 2^mwRank

attribute [local instance] Data.gg Data.gc Data.gh

namespace Data
variable (D : Data B)

def Outcome : Prop :=
  D.corank = finrank F V % 2 ∧
  Nonempty (D.G ≃+ (Fin (finrank F V - finrank F V % 2) → F)) ∧
  (finrank F V % 2 = 0 → D.mwRank = 0 ∧ Nonempty (D.H ≃+ (Fin (finrank F V) → F))) ∧
  (Finite D.H → D.mwRank = finrank F V % 2 ∧
    Nonempty (D.H ≃+ (Fin (finrank F V - finrank F V % 2) → F)))

theorem conclusion (h : Minimal B) : D.Outcome := by
  refine ⟨D.R.corank h D.corank D.kummer,D.R.identify h,?_,?_⟩
  · intro even
    exact ⟨(D.L.rank_of_injective h (D.L.injective_even h even) _ D.mw).trans even,
      D.L.entire h even⟩
  intro hi
  exact ⟨D.L.rank_of_injective h (D.L.injective_finite D.divisible) _ D.mw,
    D.L.finite_entire h D.divisible⟩

omit [Finite V] in
theorem alternating (D : Data B) : Alt B := fun x =>
  (D.R.matches_zero x x).mpr (D.R.alt _)

end Data

section Choice
variable {P : Type*} [Fintype P]
  (B : (P → F) → Pairing V) (bit : P → V → V → F)
  (law : BitLaw B bit) (sep : Separates bit) (D : ∀ u, Data (B u))

include law sep

theorem shabase : ∃ u, (D u).Outcome := by
  obtain ⟨u,h⟩ := bit_minimal B bit law sep (fun u => (D u).alternating)
  exact ⟨u,(D u).conclusion h⟩

theorem shabase_many :
    let q := 2^(finrank F V % 2)
    4*q*Fintype.card (P → F) < 3 * Fintype.card (P → F) +
      3*q*Nat.card {u // (D u).Outcome} := by
  have hm := positive_proportion B (fun u => (D u).alternating) ((balanced_iff B bit law).mpr sep)
  have he : Nat.card {u // Minimal (B u)} ≤ Nat.card {u // (D u).Outcome} :=
    Nat.card_le_card_of_injective (fun z => ⟨z.val,(D z.val).conclusion z.property⟩)
      (fun a b e => Subtype.ext (congrArg (fun z : {u // (D u).Outcome} => z.val) e))
  exact hm.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_left _ he) _)

end Choice
end Nilsson.ShaBase
end
