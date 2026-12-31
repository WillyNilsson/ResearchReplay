module

public import Nilsson.FourSharpCircle

/-! # The finite-power exception to the determinant tests -/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp

open Function Finset
open scoped Classical

variable {I U : Type*} [Fintype I] [Fintype U]

/-- The signed weight of an exterior monomial is bounded by the
number of available basis vectors of either sign. -/
theorem exterior_weight (f : I → ℤ) (x : U → I) (hx : Injective x)
    (bound : ∀ i, |f i| ≤ 1) (b : ℕ)
    (count : ∀ z : ℤ, |z| = 1 → #{i | f i = z} ≤ b) : |weight f x| ≤ b := by
  let S := fun z : ℤ => univ.filter (fun j => f (x j) = z)
  have size (z : ℤ) (hz : |z| = 1) : (S z).card ≤ b := by
    refine le_trans ?_ (count z hz)
    apply card_le_card_of_injOn x
    · exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    exact hx.injOn
  have he (j : U) : f (x j) =
      (if f (x j) = 1 then 1 else 0) - (if f (x j) = -1 then 1 else 0) := by
    have hh := abs_le.mp (bound (x j))
    split <;> split <;> omega
  have ht : weight f x = ((S 1).card:ℤ) - (S (-1)).card := by
    unfold weight
    conv_lhs => arg 2; ext j; rw [he j]
    rw [sum_sub_distrib,← sum_filter,← sum_filter]
    simp [S]
  rw [ht,abs_le]
  have h₁ := size 1 (by simp)
  have h₂ := size (-1) (by simp)
  omega

namespace Labels

variable {d : ℕ} (L : Labels I d)

theorem omit_test (hd : 0 < d) {x : U → I} (hx : Injective x)
    (h : L.Invariant x) {b : ℕ}
    (count : ∀ z : ℤ, |z| = 1 → #{i | L.trivial i = z} ≤ b)
    (small : (b:ℤ) < |∑ j, L.sig j|) : weight L.total x = 0 := by
  by_contra hn
  have hs (i : I) : |L.trivial i| ≤ 1 := by
    rw [← L.slot i]
    exact le_add_of_nonneg_left (abs_nonneg _)
  exact (not_le_of_gt small) ((L.lower hd h hn).2.trans (exterior_weight L.trivial x hx hs b count))

end Labels

def cutoff (g m : ℕ) := (m*(g-2)+2)/(m+1)
def maximum (g : ℕ) := max 4 (2*g-6)
def half (g m j : ℕ) := min j (min (m*g-j) (cutoff g m))

/-- The exact equivalence between the available CM slots and
the indicated half-length bound for q=2. -/
theorem cutoff_iff {p g m : ℕ} (hp : 2 ≤ p) (hg : 4 ≤ g) :
    p ≤ cutoff g m ↔ p+2 ≤ g ∧ p-2 ≤ m*(g-(p+2)) := by
  unfold cutoff
  rw [Nat.le_div_iff_mul_le (by omega)]
  have he : p * (m+1) = m*p+p := by ring
  have ht : m*(g-(p+2)) = m*(g-2)-m*p := by
    rw [show g-(p+2) = g-2-p by omega,Nat.mul_sub]
  rw [he,ht]
  constructor
  · intro h
    by_cases h' : p+2 ≤ g
    · omega
    have hh := Nat.mul_le_mul_left m (show g-2 ≤ p by omega)
    omega
  rintro ⟨h,h'⟩
  have hh := Nat.mul_le_mul_left m (show p ≤ g-2 by omega)
  omega

theorem finite_signature {p q g m : ℕ} (hg : 4 ≤ g) (hq : 2 ≤ q) (hp : q ≤ p)
    (hm : 1 ≤ m) (hd : p+q ≤ g) (hs : p-q ≤ m*(g-(p+q))) :
    p ≤ cutoff g m := by
  apply (cutoff_iff (by omega) hg).mpr
  refine ⟨by omega,?_⟩
  have he : m*(g-(p+2)) = m*(g-(p+q)) + m*(q-2) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  have h := Nat.mul_le_mul_right (q-2) hm
  omega

theorem cutoff_bounds {g m : ℕ} (hg : 4 ≤ g) (hm : 1 ≤ m) :
    2 ≤ cutoff g m ∧ g/2 ≤ cutoff g m ∧ cutoff g m ≤ g-2 ∧ 2*cutoff g m ≤ m*g := by
  have hlo : g/2 ≤ cutoff g m := by
    apply (cutoff_iff (by omega) hg).mpr
    have hh := Nat.mul_le_mul_right (g-(g/2+2)) hm
    omega
  have hhi := ((cutoff_iff (p:=cutoff g m) (by omega) hg).mp le_rfl).1
  refine ⟨by omega,hlo,by omega,?_⟩
  by_cases h : m = 1
  · subst m
    unfold cutoff
    omega
  have hh := Nat.mul_le_mul_right g (show 2 ≤ m by omega)
  omega

theorem finite_target {g m j : ℕ} (hg : 4 ≤ g) (hm : 1 ≤ m)
    (hj : 2 ≤ j) (ht : j ≤ m*g-2) :
    2 ≤ half g m j ∧ half g m j + 2 ≤ g ∧
    half g m j - 2 ≤ m*(g-(half g m j + 2)) ∧
    half g m j ≤ j ∧ j + half g m j ≤ m*g := by
  have h := cutoff_bounds hg hm
  have he : 2 ≤ half g m j ∧ half g m j ≤ cutoff g m := by unfold half; omega
  have hh := (cutoff_iff he.1 hg).mp he.2
  unfold half at *
  omega

end Nilsson.FourSharp

#print axioms Nilsson.FourSharp.exterior_weight
#print axioms Nilsson.FourSharp.Labels.omit_test
#print axioms Nilsson.FourSharp.cutoff_iff
#print axioms Nilsson.FourSharp.finite_signature
#print axioms Nilsson.FourSharp.cutoff_bounds
#print axioms Nilsson.FourSharp.finite_target
