import Contour.Structure
import Contour.Greedy

/-!
# Exponential controlled dimension growth

Integer scales and arbitrary integer diameter and cardinality controls.
The exponent n in the lower bounds is strictly larger than r/40.
For the sparse construction, arbitrarily large linear-control scales
coexist with bad scales s where the lower-bound exponent is s/20.
-/

noncomputable section
namespace Contour
open Classical

/-- All the common geometric and algebraic conclusions about the group. -/
structure Example {G : Type} [Group G] (T W : G) : Prop where
  generated : Subgroup.closure ({T,W} : Set G) = ⊤
  residual : ResiduallyTwo G
  height : ∃ f : G →* Multiplicative ℤ, Function.Surjective f ∧ LocallyFiniteKernel f
  dimension : ∀ r : ℕ, 0 < r →
    (∃ D, Colors T W 2 r D) ∧ (∀ D, ¬Colors T W 1 r D)

namespace Diagonal

theorem example_group (Y : Set ℕ) (M : ℕ → ℕ) : Example (a Y M) (b Y M) where
  generated := generated Y M
  residual := residual Y M
  height := ⟨_,(height Y M).onto,
    (height Y M).local_finite (generated Y M) (finite Y M)⟩
  dimension := dimension_one Y M

theorem dyadic {r : ℕ} (hr : 40 ≤ r) :
    ∃ j, 20 * width j ≤ r ∧ r < 40 * width j := by
  induction r,hr using Nat.le_induction with
  | base => exact ⟨0,by decide,by decide⟩
  | succ r _ ih =>
    obtain ⟨j,hj,hj'⟩ := ih
    by_cases h : r+1 < 40 * width j
    · exact ⟨j,by omega,h⟩
    have hnext : width (j+1) = width j * 2 := pow_succ _ _
    exact ⟨j+1,by omega,by omega⟩

/-- Taking a maximum permits controls without a monotonicity assumption. -/
def cutoff (D F : ℕ → ℕ) (j : ℕ) :=
  (2^(width j)+1) * (Finset.range (40*width j+1)).sup (fun r ↦ max (5^(D r)) (F r))

theorem cutoff_spec (D F : ℕ → ℕ) {j r : ℕ} (h : r ≤ 40 * width j) :
    (2^(width j)+1)*5^(D r) ≤ cutoff D F j ∧
    (2^(width j)+1)*F r ≤ cutoff D F j := by
  have hh := Finset.le_sup (f := fun r ↦ max (5^(D r)) (F r))
    (Finset.mem_range.mpr (show r < 40 * width j+1 by omega))
  exact ⟨Nat.mul_le_mul_left _ ((le_max_left _ _).trans hh),
    Nat.mul_le_mul_left _ ((le_max_right _ _).trans hh)⟩

variable (M : ℕ → ℕ)

/-- At index j, choose a good radius before choosing any later retained level. -/
def radius (j : ℕ) := Difference.threshold (Prefix M j) + 2 + 20*width j

def sparseIndex : ℕ → ℕ
  | 0 => 0
  | i+1 => 4 * radius M (sparseIndex i) + 1

theorem radius_gt (j : ℕ) : j < radius M j := by
  unfold radius
  have := width_gt j
  omega

theorem sparse_strict : StrictMono (sparseIndex M) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [sparseIndex]
  have := radius_gt M (sparseIndex M i)
  omega

theorem sparse_bound (i : ℕ) : i ≤ sparseIndex M i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (sparse_strict M (Nat.lt_succ_self i)))

def sparse := Set.range (sparseIndex M)

theorem sparse_good (i : ℕ) :
    Colors (a (sparse M) M) (b (sparse M) M) 2 (radius M (sparseIndex M i))
      (24 * radius M (sparseIndex M i)) := by
  let j := sparseIndex M i
  apply good (J := j) _ _ (by unfold radius; omega) (by unfold radius j; omega)
  rintro k ⟨l,rfl⟩ hkl
  have hl : i+1 ≤ l := (sparse_strict M).lt_iff_lt.mp hkl
  have hn := (sparse_strict M).monotone hl
  rw [sparseIndex] at hn
  have := width_gt (sparseIndex M l)
  omega

end Diagonal

open Diagonal

/-- Theorem 1 at integer scales, with common diameter and set-size controls. -/
theorem prescribed (D F : ℕ → ℕ) :
    ∃ (G : Type) (_ : Group G) (T W : G), Example T W ∧
      ∀ r : ℕ, 40 ≤ r → ∃ n : ℕ, r < 40*n ∧
        (∀ q : ℕ, Colors T W q r (D r) → 2^n ≤ q) ∧
        Colors T W (4^(r+1)) r (D r) ∧
        (∀ A : Finset G, A.Nonempty → A.card ≤ F r →
          (2^n-1)*A.card < (enlargeSet T W A (r/2)).card) := by
  let M := cutoff D F
  let Y : Set ℕ := Set.univ
  refine ⟨Carrier Y M,inferInstance,a Y M,b Y M,example_group Y M,?_⟩
  intro r hr
  obtain ⟨j,hj,hj'⟩ := dyadic hr
  obtain ⟨hd,hf⟩ := cutoff_spec D F hj'.le
  refine ⟨width j,hj',fun _ h ↦ lower Y M (Set.mem_univ j) hj hd h,upper ..,?_⟩
  intro A ha hac
  exact growth Y M (Set.mem_univ j) (by omega) A ha ((Nat.mul_le_mul_left _ hac).trans hf)

/-- Theorem 2 at integer scales. Both kinds of scales exceed every threshold R. -/
theorem oscillation (D : ℕ → ℕ) :
    ∃ (G : Type) (_ : Group G) (T W : G), Example T W ∧
      ∀ R : ℕ, (∃ r, R < r ∧ Colors T W 2 r (24*r)) ∧
        (∃ n, R < 20*n ∧ ∀ q : ℕ, Colors T W q (20*n) (D (20*n)) → 2^n ≤ q) := by
  let M := cutoff D D
  let Y := sparse M
  refine ⟨Carrier Y M,inferInstance,a Y M,b Y M,example_group Y M,?_⟩
  intro R
  let j := sparseIndex M R
  have hr : R ≤ j := sparse_bound M R
  refine ⟨⟨radius M j,hr.trans_lt (radius_gt M j),sparse_good M R⟩,?_⟩
  have hn := width_gt j
  have hd := (cutoff_spec D D (j := j) (r := 20*width j) (by omega)).1
  exact ⟨width j,by omega,fun _ h ↦ lower Y M (j := j) ⟨R,rfl⟩ le_rfl hd h⟩

end Contour
