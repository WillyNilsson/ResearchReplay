import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

/-!
# BalanceTelescoping

Algebraic core of the "one numerical division" argument (Section 5).

* `telescoping`: `[L, ∑_{u<k} L^u R L^(k-1-u)] = [L^k, R]` in any ring, including `k = 0`.
* Under `J*J = 1` and `L*J = -(J*L)` we prove the signed Segre division
  (`B_j`-type class `h = [L^k,R]` gives `J*h = L*X + X*L`) and the exact converse
  `J*h ∈ {L*X + X*L} ↔ h ∈ {[L,S]}`, also modulo an ideal (a subgroup closed under
  left multiplication, in particular any two-sided ideal) and through a `RingHom`.
* A weighted-sum version.

Scope note: the step in the manuscript from `h = [L,S]` (numerically) back to `B_j`
uses nilpotence, Newton's identities and statement (2) of the paper; that geometric
input is outside the scope of this purely algebraic file and is not formalized.
-/

namespace BalanceTelescoping

open Finset

variable {A : Type*} [Ring A]

/-- The telescoping element `S = ∑_{u<k} L^u R L^(k-1-u)`. -/
def tele (L R : A) (k : ℕ) : A :=
  ∑ u ∈ Finset.range k, L ^ u * R * L ^ (k - 1 - u)

lemma tele_succ (L R : A) (k : ℕ) :
    tele L R (k + 1) = tele L R k * L + L ^ k * R := by
  unfold tele
  rw [Finset.sum_range_succ, Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro u hu
    have hu' := Finset.mem_range.mp hu
    have e : k + 1 - 1 - u = (k - 1 - u) + 1 := by omega
    rw [e, pow_succ, ← mul_assoc]
  · have e : k + 1 - 1 - k = 0 := by omega
    rw [e, pow_zero, mul_one]

-- Scope: noncommutative telescoping formula in an arbitrary ring, all k (including 0).
theorem telescoping (L R : A) (k : ℕ) :
    L * tele L R k - tele L R k * L = L ^ k * R - R * L ^ k := by
  induction k with
  | zero => simp [tele]
  | succ k ih =>
    have e : L ^ (k + 1) = L * L ^ k := pow_succ' L k
    have e2 : L * L ^ k = L ^ k * L := (pow_succ' L k).symm.trans (pow_succ L k)
    calc L * tele L R (k + 1) - tele L R (k + 1) * L
        = (L * tele L R k - tele L R k * L) * L + (L * L ^ k) * R - L ^ k * R * L := by
          rw [tele_succ]
          simp only [mul_add, add_mul, sub_mul, mul_assoc]
          abel
      _ = (L ^ k * R - R * L ^ k) * L + (L * L ^ k) * R - L ^ k * R * L := by rw [ih]
      _ = (L * L ^ k) * R - R * (L ^ k * L) := by
          simp only [sub_mul, mul_assoc]
          abel
      _ = L ^ (k + 1) * R - R * L ^ (k + 1) := by rw [← e2, ← e]

lemma anti {L J : A} (hLJ : L * J = -(J * L)) (S : A) :
    L * (J * S) + (J * S) * L = -(J * (L * S - S * L)) := by
  calc L * (J * S) + J * S * L = (L * J) * S + J * S * L := by rw [← mul_assoc L J S]
    _ = -(J * L) * S + J * S * L := by rw [hLJ]
    _ = -(J * (L * S - S * L)) := by
        simp only [mul_sub, neg_mul, mul_assoc]
        abel

lemma anti2 {L J : A} (hLJ : L * J = -(J * L)) (S : A) :
    L * (-(J * S)) + (-(J * S)) * L = J * (L * S - S * L) := by
  rw [mul_neg, neg_mul, ← neg_add, anti hLJ, neg_neg]

lemma key {L J : A} (hLJ : L * J = -(J * L)) (X : A) :
    L * (-(J * X)) - (-(J * X)) * L = J * (L * X + X * L) := by
  calc L * (-(J * X)) - (-(J * X)) * L = -((L * J) * X) + J * X * L := by
        simp only [mul_neg, neg_mul, sub_neg_eq_add, mul_assoc]
    _ = -(-(J * L) * X) + J * X * L := by rw [hLJ]
    _ = J * (L * X + X * L) := by
        simp only [neg_mul, neg_neg, mul_add, mul_assoc]

lemma helper {J : A} (hJ : J * J = 1) (h Y : A) : h - J * Y = J * (J * h - Y) := by
  rw [mul_sub, ← mul_assoc, hJ, one_mul]

-- Scope: signed Segre division: a class h = [L^k,R] (any degree k) has J*h divisible by
-- the anticommutator action X ↦ L*X + X*L, with explicit divisor -(J*S).
theorem segre_division {L J R h : A} (hLJ : L * J = -(J * L)) (k : ℕ)
    (hh : h = L ^ k * R - R * L ^ k) :
    J * h = L * (-(J * tele L R k)) + (-(J * tele L R k)) * L := by
  rw [anti2 hLJ, telescoping, hh]

-- Scope: converse: any divisor X of J*h gives h = [L, S] with S = -(J*X).
theorem segre_converse {L J h X : A} (hJ : J * J = 1) (hLJ : L * J = -(J * L))
    (hX : J * h = L * X + X * L) :
    L * (-(J * X)) - (-(J * X)) * L = h := by
  rw [key hLJ, ← hX, ← mul_assoc, hJ, one_mul]

-- Scope: exact equivalence of divisibility of J*h and h being an L-commutator.
theorem segre_iff {L J h : A} (hJ : J * J = 1) (hLJ : L * J = -(J * L)) :
    (∃ X, J * h = L * X + X * L) ↔ ∃ S, h = L * S - S * L := by
  constructor
  · rintro ⟨X, hX⟩
    exact ⟨-(J * X), (segre_converse hJ hLJ hX).symm⟩
  · rintro ⟨S, hS⟩
    exact ⟨-(J * S), by rw [anti2 hLJ, hS]⟩

-- Scope: the same equivalence modulo I, where I is an additive subgroup closed under
-- left multiplication (in particular any two-sided ideal), expressed as a relation.
theorem segre_iff_mod {L J h : A} (hJ : J * J = 1) (hLJ : L * J = -(J * L))
    (I : AddSubgroup A) (hl : ∀ a b : A, b ∈ I → a * b ∈ I) :
    (∃ X, J * h - (L * X + X * L) ∈ I) ↔ ∃ S, h - (L * S - S * L) ∈ I := by
  constructor
  · rintro ⟨X, hX⟩
    refine ⟨-(J * X), ?_⟩
    rw [key hLJ, helper hJ]
    exact hl J _ hX
  · rintro ⟨S, hS⟩
    refine ⟨-(J * S), ?_⟩
    rw [anti2 hLJ, ← mul_sub]
    exact hl J _ hS

-- Scope: signed Segre division modulo I starting from h ≡ [L^k,R] mod I.
theorem segre_division_mod {L J R h : A} (hLJ : L * J = -(J * L)) (k : ℕ)
    (I : AddSubgroup A) (hl : ∀ a b : A, b ∈ I → a * b ∈ I)
    (hB : h - (L ^ k * R - R * L ^ k) ∈ I) :
    J * h - (L * (-(J * tele L R k)) + (-(J * tele L R k)) * L) ∈ I := by
  rw [anti2 hLJ, telescoping, ← mul_sub]
  exact hl J _ hB

-- Scope: converse modulo the kernel of a ring homomorphism f.
theorem segre_converse_hom {B : Type*} [Ring B] (f : A →+* B) {L J h : A}
    (hJ : J * J = 1) (hLJ : L * J = -(J * L)) {X : A}
    (hX : f (J * h) = f (L * X + X * L)) :
    f h = f (L * (-(J * X)) - (-(J * X)) * L) := by
  have hJ' : f J * f J = 1 := by rw [← map_mul, hJ, map_one]
  have hLJ' : f L * f J = -(f J * f L) := by rw [← map_mul, hLJ, map_neg, map_mul]
  simp only [map_mul, map_add] at hX
  simp only [map_sub, map_mul, map_neg]
  exact (segre_converse hJ' hLJ' hX).symm

-- Scope: signed Segre division modulo the kernel of a ring homomorphism f.
theorem segre_division_hom {B : Type*} [Ring B] (f : A →+* B) {L J R h : A}
    (hLJ : L * J = -(J * L)) (k : ℕ) (hB : f h = f (L ^ k * R - R * L ^ k)) :
    f (J * h) = f (L * (-(J * tele L R k)) + (-(J * tele L R k)) * L) := by
  rw [anti2 hLJ, telescoping, map_mul, map_mul, hB]

-- Scope: weighted telescoping: a weighted sum of classes [L^{k_j}, R_j] is an L-commutator.
theorem weighted_telescoping {K ι : Type*} [CommSemiring K] [Algebra K A]
    (s : Finset ι) (c : ι → K) (k : ι → ℕ) (L : A) (R : ι → A) :
    ∑ j ∈ s, c j • (L ^ k j * R j - R j * L ^ k j)
      = L * (∑ j ∈ s, c j • tele L (R j) (k j))
        - (∑ j ∈ s, c j • tele L (R j) (k j)) * L := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, telescoping]

-- Scope: weighted signed Segre division: one division for the weighted sum of classes.
theorem weighted_segre_division {K ι : Type*} [CommSemiring K] [Algebra K A]
    (s : Finset ι) (c : ι → K) (k : ι → ℕ) {L J : A} (R : ι → A)
    (hLJ : L * J = -(J * L)) :
    J * (∑ j ∈ s, c j • (L ^ k j * R j - R j * L ^ k j))
      = L * (-(J * ∑ j ∈ s, c j • tele L (R j) (k j)))
        + (-(J * ∑ j ∈ s, c j • tele L (R j) (k j))) * L := by
  rw [anti2 hLJ, weighted_telescoping]

end BalanceTelescoping

#print axioms BalanceTelescoping.telescoping
#print axioms BalanceTelescoping.segre_division
#print axioms BalanceTelescoping.segre_converse
#print axioms BalanceTelescoping.segre_iff
#print axioms BalanceTelescoping.segre_iff_mod
#print axioms BalanceTelescoping.segre_division_mod
#print axioms BalanceTelescoping.segre_converse_hom
#print axioms BalanceTelescoping.segre_division_hom
#print axioms BalanceTelescoping.weighted_telescoping
#print axioms BalanceTelescoping.weighted_segre_division
