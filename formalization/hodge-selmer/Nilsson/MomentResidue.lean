module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Labels for symmetric rank-one blocks at squarefree moduli

The first nonzero diagonal entry identifies a row encoding the whole
matrix over a field. For squarefree d one such row per prime gives
exactly d^m possible labels for an m by m block. Equality of labels
forces entrywise congruence modulo d.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Moment
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
  {k : Type*} [Field k]

/-- Every diagonal pivot gives the symmetric minor identity. -/
def Pivot (A : ι → ι → k) : Prop :=
  ∀ r i j, A r i * A r j = A r r * A i j

def diagonal (A : ι → ι → k) : Finset ι := univ.filter (fun i => A i i ≠ 0)

/-- The pivot is determined by the nonzero pattern of the output. -/
def pivotRow (A : ι → ι → k) : ι → k :=
  if h : (diagonal A).Nonempty then A ((diagonal A).min' h) else 0

private theorem diagonal_row {A : ι → ι → k} (hA : Pivot A) :
    diagonal A = univ.filter (fun i => pivotRow A i ≠ 0) := by
  ext i
  simp only [diagonal, mem_filter, mem_univ, true_and]
  unfold pivotRow
  split
  next h =>
    let r := (diagonal A).min' h
    have hr : A r r ≠ 0 := (mem_filter.mp (min'_mem _ h)).2
    change A i i ≠ 0 ↔ A r i ≠ 0
    rw [← mul_ne_zero_iff_left hr, ← hA r i i, mul_ne_zero_iff, and_self]
  next h =>
    have hn : A i i = 0 := by
      by_contra hn
      exact h ⟨i,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
    simp [hn]

theorem pivotRow_injective {A B : ι → ι → k} (hA : Pivot A) (hB : Pivot B)
    (he : pivotRow A = pivotRow B) : A = B := by
  have hd : diagonal A = diagonal B := by rw [diagonal_row hA, diagonal_row hB, he]
  by_cases hn : (diagonal B).Nonempty
  · let r := (diagonal B).min' hn
    have hr : B r r ≠ 0 := (mem_filter.mp (min'_mem _ hn)).2
    unfold pivotRow at he
    rw [hd,dite_eq_left hn,dite_eq_left hn] at he
    change A r = B r at he
    funext i j
    apply mul_left_cancel₀ hr
    rw [← hB r i j, ← he, hA r i j]
  · have zero (C : ι → ι → k) (hc : Pivot C) (h : diagonal C = diagonal B) :
        C = 0 := by
      funext i j
      have hi : C i i = 0 := by
        by_contra hi
        exact hn ⟨i, h ▸ (mem_filter.mpr ⟨mem_univ _,hi⟩ : i ∈ diagonal C)⟩
      have H := hc i j j
      rw [hi, zero_mul] at H
      exact mul_self_eq_zero.mp H
    exact (zero A hA hd).trans (zero B hB rfl).symm

/-- Symmetric minors over the integers at the indicated modulus. -/
def Block (d : ℕ) (A : ι → ι → ℤ) : Prop :=
  ∀ r i j, (d : ℤ) ∣ A r i * A r j - A r r * A i j

abbrev Labels (d : ℕ) (ι : Type*) :=
  ∀ p : ↥d.primeFactors, ι → ZMod p.val


instance (d : ℕ) (ι : Type*) [Fintype ι] : Finite (Labels d ι) := by
  let h : ∀ p : ↥d.primeFactors, Fact p.val.Prime :=
    fun p => ⟨(Nat.mem_primeFactors.mp p.property).1⟩
  unfold Labels
  infer_instance

omit [LinearOrder ι] in
theorem label_count {d : ℕ} (hd : Squarefree d) :
    Nat.card (Labels d ι) = d^(Fintype.card ι) := by
  let h : ∀ p : ↥d.primeFactors, Fact p.val.Prime :=
    fun p => ⟨(Nat.mem_primeFactors.mp p.property).1⟩
  unfold Labels
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [Fintype.card_fun, ZMod.card]
  rw [prod_pow]
  congr 1
  change ∏ p ∈ d.primeFactors.attach, p.val = d
  rw [prod_attach d.primeFactors (fun x => x), Nat.prod_primeFactors_of_squarefree hd]

def label (d : ℕ) (A : ι → ι → ℤ) : Labels d ι := fun p =>
  letI : Fact p.val.Prime := ⟨(Nat.mem_primeFactors.mp p.property).1⟩
  pivotRow (fun i j => (A i j : ZMod p.val))

omit [Fintype ι] [LinearOrder ι] in
private theorem Block.pivot {d p : ℕ} [Fact p.Prime] {A : ι → ι → ℤ}
    (h : Block d A) (hp : p ∣ d) :
    Pivot (fun i j => (A i j : ZMod p)) := by
  intro r i j
  have H := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
    (dvd_trans (Int.ofNat_dvd.mpr hp) (h r i j))
  rwa [Int.cast_sub,Int.cast_mul,Int.cast_mul,sub_eq_zero] at H

/-- At squarefree modulus d, coincident labels give coincident residue classes. -/
theorem label_congruent {d : ℕ} (hd : Squarefree d) {A B : ι → ι → ℤ}
    (hA : Block d A) (hB : Block d B) (h : label d A = label d B) (i j : ι) :
    (d : ℤ) ∣ A i j - B i j := by
  rw [Int.natCast_dvd]
  by_cases hz : (A i j - B i j).natAbs = 0
  · rw [hz]; exact dvd_zero d
  rw [← Nat.prod_primeFactors_of_squarefree hd, Nat.prod_primeFactors_dvd_iff hz]
  intro p hp
  obtain ⟨hprime,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  let _ : Fact p.Prime := ⟨hprime⟩
  have he := pivotRow_injective (hA.pivot hpd) (hB.pivot hpd) (congrFun h ⟨p,hp⟩)
  refine Nat.mem_primeFactors.mpr ⟨hprime,Int.natCast_dvd.mp ?_,hz⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  exact congrFun (congrFun he i) j

end Nilsson.Moment
end
