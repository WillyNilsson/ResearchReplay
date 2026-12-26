import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# From absence of a charge to a finite imbalance

For a family of pairs of sets, assume no finitely additive probability on all
subsets equates each pair. The assumption holds, in particular, if no charge
on the Borel sets equates these pairs of Borel sets, by restriction.

We apply geometric Hahn–Banach to bounded functions on the discrete copy of
the underlying set. We then scale the coefficients and round down, absorbing
the total possible error using the strict uniform gap. If inverse pairs are
available, reversing negatively weighted pairs gives the required finite list.
-/

open Set
open scoped Classical BoundedContinuousFunction

noncomputable section

namespace BorelDuality

variable {X ι : Type*}

/-- An invariant finitely additive probability for a family of pairs. -/
def Charge (A B : ι → Set X) (μ : Set X → ℝ) : Prop :=
  μ univ = 1 ∧ (∀ s, 0 ≤ μ s) ∧
  (∀ s t, Disjoint s t → μ (s ∪ t) = μ s + μ t) ∧
  ∀ i, μ (A i) = μ (B i)

/-- The signed unit contribution of one pair at a point. -/
def diff (s t : Set X) (x : X) : ℝ :=
  (if x ∈ s then 1 else 0) - (if x ∈ t then 1 else 0)

section Separation

variable [TopologicalSpace X]

private def cone (X : Type*) [TopologicalSpace X] : Set (X →ᵇ ℝ) :=
  {f | ∃ ε : ℝ, 0 < ε ∧ ∀ x, ε ≤ f x}

private theorem convex_cone : Convex ℝ (cone X) := by
  rintro f ⟨u, hu, hf⟩ g ⟨v, hv, hg⟩ a b ha hb hab
  refine ⟨min u v, lt_min hu hv, fun x => ?_⟩
  change min u v ≤ a * f x + b * g x
  calc
    min u v = (a + b) * min u v := by rw [hab, one_mul]
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left ((min_le_left u v).trans (hf x)) ha)
        (mul_le_mul_of_nonneg_left ((min_le_right u v).trans (hg x)) hb)

private theorem open_cone : IsOpen (cone X) := by
  rw [Metric.isOpen_iff]
  rintro f ⟨u, hu, hf⟩
  refine ⟨u/2, half_pos hu, ?_⟩
  intro g hg
  refine ⟨u/2, half_pos hu, fun x => ?_⟩
  have hd := (BoundedContinuousFunction.dist_coe_le_dist (f := g) (g := f) x).trans_lt
    (Metric.mem_ball.mp hg)
  rw [Real.dist_eq, abs_lt] at hd
  linarith [hf x, hd.1]

variable [DiscreteTopology X]

private def ind (s : Set X) : X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun x => if x ∈ s then (1 : ℝ) else 0) 1 (by intro x; by_cases h : x ∈ s <;> simp [h])

private theorem ind_apply (s : Set X) (x : X) :
    ind s x = if x ∈ s then 1 else 0 := rfl

private theorem ind_union {s t : Set X} (h : Disjoint s t) :
    ind (s ∪ t) = ind s + ind t := by
  ext x
  by_cases hs : x ∈ s
  · have ht := Set.disjoint_left.mp h hs
    simp [ind_apply, hs, ht]
  · simp [ind_apply, hs]

private theorem meet_cone (A B : ι → Set X) (hn : ¬∃ μ, Charge A B μ) :
    ∃ f ∈ Submodule.span ℝ (range fun i => ind (A i) - ind (B i)), f ∈ cone X := by
  let V := Submodule.span ℝ (range fun i => ind (A i) - ind (B i))
  by_contra h
  have hd : Disjoint (cone X) (V : Set (X →ᵇ ℝ)) :=
    Set.disjoint_left.mpr fun f hf hv => h ⟨f, hv, hf⟩
  obtain ⟨L, u, hL, hV⟩ := geometric_hahn_banach_open convex_cone open_cone V.convex hd
  have hu : u ≤ 0 := by simpa using hV 0 V.zero_mem
  have hunit : L (ind univ) < 0 :=
    (hL _ ⟨1, zero_lt_one, fun x => by simp [ind_apply]⟩).trans_le hu
  have hneg (s : Set X) : L (ind s) ≤ 0 := by
    by_contra! hpos
    let a := -L (ind univ) / L (ind s)
    have ha : 0 ≤ a := div_nonneg (neg_nonneg.mpr hunit.le) hpos.le
    have hc : ind univ + a • ind s ∈ cone X := by
      refine ⟨1, zero_lt_one, fun x => ?_⟩
      change 1 ≤ ind univ x + a * ind s x
      by_cases hx : x ∈ s <;> simp [ind_apply, hx, ha]
    have hlt := (hL _ hc).trans_le hu
    have ha' : a * L (ind s) = -L (ind univ) := div_mul_cancel₀ _ hpos.ne'
    rw [map_add, map_smul, smul_eq_mul, ha'] at hlt
    linarith
  have hann (f : X →ᵇ ℝ) (hf : f ∈ V) : L f = 0 := by
    by_contra hne
    have hle := hV _ (V.smul_mem ((u-1) / L f) hf)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hle
    linarith
  apply hn
  refine ⟨fun s => L (ind s) / L (ind univ), div_self hunit.ne,
    fun s => div_nonneg_of_nonpos (hneg s) hunit.le, ?_, ?_⟩
  · intro s t hst
    change L (ind (s ∪ t)) / _ = _ + _
    rw [ind_union hst, map_add, add_div]
  · intro i
    have hz := hann (ind (A i) - ind (B i)) (Submodule.subset_span (mem_range_self i))
    rw [map_sub] at hz
    exact congrArg (· / L (ind univ)) (sub_eq_zero.mp hz)

end Separation

/-- A finite real combination with a positive uniform lower bound. -/
theorem real_gap (A B : ι → Set X) (hn : ¬∃ μ, Charge A B μ) :
    ∃ (s : Finset ι) (c : ι → ℝ) (ε : ℝ), 0 < ε ∧
      ∀ x : X, ε ≤ ∑ i ∈ s, c i * diff (A i) (B i) x := by
  letI : TopologicalSpace X := ⊥
  letI : DiscreteTopology X := ⟨rfl⟩
  obtain ⟨f, hf, ε, hε, hfx⟩ := meet_cone A B hn
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  refine ⟨c.support, c, ε, hε, fun x => ?_⟩
  let ev : (X →ᵇ ℝ) →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
  have he := congrArg ev hc
  rw [Finsupp.sum, map_sum] at he
  exact (hfx x).trans (le_of_eq he.symm)


/-- Uniform positivity allows rounding after one common dilation. The signed
coefficients are integers, with the inequality interpreted in the reals. -/
theorem integer_gap (A B : ι → Set X) (hn : ¬∃ μ, Charge A B μ) :
    ∃ (s : Finset ι) (z : ι → ℤ),
      ∀ x : X, 1 ≤ ∑ i ∈ s, (z i : ℝ) * diff (A i) (B i) x := by
  obtain ⟨s, c, ε, hε, hc⟩ := real_gap A B hn
  let k := ((s.card : ℝ) + 1) / ε
  have hk : 0 ≤ k := div_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) hε.le
  let z : ι → ℤ := fun i => ⌊k * c i⌋
  refine ⟨s, z, fun x => ?_⟩
  have hterm (i : ι) :
      k * (c i * diff (A i) (B i) x) ≤ (z i : ℝ) * diff (A i) (B i) x + 1 := by
    have hl : (z i : ℝ) ≤ k * c i := Int.floor_le _
    have hu : k * c i < (z i : ℝ) + 1 := Int.lt_floor_add_one _
    by_cases ha : x ∈ A i <;> by_cases hb : x ∈ B i <;>
      simp only [diff, if_pos, if_false, ha, hb] <;> linarith
  have ht := Finset.sum_le_sum (s := s) (fun i _ => hterm i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at ht
  have hsum := (mul_le_mul_of_nonneg_left (hc x) hk).trans ht
  have hke : k * ε = (s.card : ℝ) + 1 := div_mul_cancel₀ _ hε.ne'
  rw [hke] at hsum
  linarith

/-- Turn integral coefficients into repetitions of a pair or its inverse. -/
theorem finite_imbalance (A B : ι → Set X)
    (hrev : ∀ i, ∃ j, A j = B i ∧ B j = A i)
    (hn : ¬∃ μ, Charge A B μ) :
    ∃ (D : ℕ) (u : Fin D → ι), ∀ x : X,
      (Finset.univ.filter (fun j => x ∈ B (u j))).card <
      (Finset.univ.filter (fun j => x ∈ A (u j))).card := by
  obtain ⟨s, z, hz⟩ := integer_gap A B hn
  let rev : ι → ι := fun i => (hrev i).choose
  have hr (i : ι) : A (rev i) = B i ∧ B (rev i) = A i := (hrev i).choose_spec
  let pick : ι → ι := fun i => if 0 ≤ z i then i else rev i
  let J := (i : s) × Fin (z i).natAbs
  let pair : J → ι := fun j => pick j.1
  let e := (Fintype.equivFin J).symm
  let u := pair ∘ e
  refine ⟨Fintype.card J, u, fun x => ?_⟩
  let w : ι → ℝ := fun i => diff (A i) (B i) x
  have rep (i : ι) : ((z i).natAbs : ℝ) * w (pick i) = (z i : ℝ) * w i := by
    rw [Nat.cast_natAbs]
    by_cases h : 0 ≤ z i
    · simp [pick, h, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.mp h), Int.cast_neg]
      simp only [pick, if_neg h, w, hr, diff]
      ring
  have hsum : ∑ j, w (u j) = ∑ i ∈ s, (z i : ℝ) * w i := by
    calc
      _ = ∑ j : J, w (pair j) := e.sum_comp (fun j => w (pair j))
      _ = ∑ i : s, ((z i).natAbs : ℝ) * w (pick i) := by
        dsimp only [J, pair]
        rw [Fintype.sum_sigma]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ i : s, (z i : ℝ) * w i := Finset.sum_congr rfl fun i _ => rep i
      _ = _ := Finset.sum_coe_sort s (fun i => (z i : ℝ) * w i)
  have hp : 0 < ∑ j, w (u j) := by rw [hsum]; exact zero_lt_one.trans_le (hz x)
  rw [← Nat.cast_lt (α := ℝ), Finset.natCast_card_filter, Finset.natCast_card_filter]
  apply sub_pos.mp
  rw [← Finset.sum_sub_distrib]
  exact hp

end BorelDuality
#print axioms BorelDuality.finite_imbalance
