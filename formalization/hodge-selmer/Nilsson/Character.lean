module

public import Mathlib.Algebra.Order.Ring.StandardPart
public import Mathlib.Algebra.Order.Ring.Ordering.Basic
public import Mathlib.Algebra.Order.Ring.Cone
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Order.Zorn
public import Mathlib.Tactic.Ring

/-!
# A real character from the primitive tests

Proposition `choice` in real.tex, conditional on the input Lemmas `proper` and
`bounds`. We construct the ordering by maximality, order the fraction field
of its support quotient and apply the standard part to the entire generated
algebra. An order on the original coefficient field is never assumed.
-/

@[expose] public section
namespace Nilsson.Character

variable {A F : Type*} [CommRing A] [Field F]

/-- Adjoining a sign to a preordering P gives expressions a+bz. -/
def withSign (P : Subsemiring A) (hp : P.IsPreordering) (z : A) : Subsemiring A where
  carrier := {x | ∃ a ∈ P, ∃ b ∈ P, a + b*z = x}
  zero_mem' := ⟨0, P.zero_mem, 0, P.zero_mem, by ring⟩
  one_mem' := ⟨1, P.one_mem, 0, P.zero_mem, by ring⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    exact ⟨a+c, P.add_mem ha hc, b+d, P.add_mem hb hd, by ring⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, d, hd, rfl⟩
    exact ⟨a*c + b*d*z^2, P.add_mem (P.mul_mem ha hc)
      (P.mul_mem (P.mul_mem hb hd) (hp.pow_two_mem z)), a*d + b*c,
      P.add_mem (P.mul_mem ha hd) (P.mul_mem hb hc), by ring⟩

theorem maximal_preordering (h : ¬ IsSumSq (-1 : A)) :
    ∃ P : Subsemiring A, Maximal (fun Q => Q.IsPreordering) P := by
  let s := {Q : Subsemiring A | Q.IsPreordering}
  have hbase : Subsemiring.sumSq A ∈ s := by
    exact Subsemiring.IsPreordering.of_sumSq_le le_rfl (fun hn =>
      h (Subsemiring.mem_sumSq.mp hn))
  suffices ∃ P, Subsemiring.sumSq A ≤ P ∧ Maximal (· ∈ s) P by
    obtain ⟨P, _, hP⟩ := this
    exact ⟨P, hP⟩
  apply zorn_le_nonempty₀ s _ _ hbase
  intro c hc hchain y hy
  let : Nonempty c := ⟨⟨y, hy⟩⟩
  let D : c → Subsemiring A := fun i => i.1
  have hd : Directed (· ≤ ·) D := by
    intro i j
    obtain ⟨k, hk, hi, hj⟩ := hchain.directedOn i i.2 j j.2
    exact ⟨⟨k, hk⟩, hi, hj⟩
  refine ⟨⨆ i, D i, ?_, fun z hz => le_iSup D ⟨z, hz⟩⟩
  have hyp : y.IsPreordering := hc hy
  apply Subsemiring.IsPreordering.of_sumSq_le (hyp.sumSq_le.trans (le_iSup D ⟨y, hy⟩))
  intro hneg
  obtain ⟨i, hi⟩ := (Subsemiring.mem_iSup_of_directed hd).mp hneg
  have hp : (D i).IsPreordering := hc i.2
  exact hp.neg_one_notMem hi

theorem obstruction {P : Subsemiring A} (h : Maximal (fun Q => Q.IsPreordering) P)
    (z : A) (hz : z ∉ P) : ∃ a ∈ P, ∃ b ∈ P, a + b*z = -1 := by
  let Q := withSign P h.1 z
  have hPQ : P ≤ Q := fun x hx => ⟨x, hx, 0, P.zero_mem, by ring⟩
  have hzQ : z ∈ Q := ⟨0, P.zero_mem, 1, P.one_mem, by ring⟩
  suffices -1 ∈ Q from this
  by_contra hn
  exact hz ((h.2 (Subsemiring.IsPreordering.of_sumSq_le
    (h.1.sumSq_le.trans hPQ) hn) hPQ) hzQ)

/-- Totality and primality of the support follow together from a single
two-sign obstruction: if -(xy) is positive then at least one of x,y is. -/
theorem ordering_of_maximal {P : Subsemiring A}
    (h : Maximal (fun Q => Q.IsPreordering) P) : P.IsOrdering := by
  apply h.1.isOrdering_iff.mpr
  intro x y hneg
  by_contra! hbad
  obtain ⟨a, ha, b, hb, he⟩ := obstruction h x hbad.1
  obtain ⟨c, hc, d, hd, hf⟩ := obstruction h y hbad.2
  have hv : a + c + a*c + b*d*(-(x*y)) = -1 := by
    calc
      _ = a + c + a*c - (b*x)*(d*y) := by ring
      _ = -1 := by rw [eq_sub_of_add_eq' he, eq_sub_of_add_eq' hf]; ring
  exact h.1.neg_one_notMem (hv ▸ P.add_mem (P.add_mem (P.add_mem ha hc) (P.mul_mem ha hc))
    (P.mul_mem (P.mul_mem hb hd) hneg))

/-- Positive fractions represented with positive nonzero denominator. -/
def fractions (P : Subsemiring A) (f : A →+* F) : Subsemiring F where
  carrier := {x | ∃ a ∈ P, ∃ b ∈ P, f b ≠ 0 ∧ x * f b = f a}
  zero_mem' := ⟨0, P.zero_mem, 1, P.one_mem, by simp⟩
  one_mem' := ⟨1, P.one_mem, 1, P.one_mem, by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha, b, hb, hb0, hx⟩ ⟨c, hc, d, hd, hd0, hy⟩
    refine ⟨a*d+c*b, P.add_mem (P.mul_mem ha hd) (P.mul_mem hc hb), b*d, P.mul_mem hb hd,
      by rw [map_mul]; exact mul_ne_zero hb0 hd0, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ← hx, ← hy]
    ring
  mul_mem' := by
    rintro x y ⟨a, ha, b, hb, hb0, hx⟩ ⟨c, hc, d, hd, hd0, hy⟩
    refine ⟨a*c, P.mul_mem ha hc, b*d, P.mul_mem hb hd,
      by rw [map_mul]; exact mul_ne_zero hb0 hd0, ?_⟩
    rw [map_mul, map_mul, ← hx, ← hy]
    ring

theorem fractions_pointed (P : Subsemiring A) (f : A →+* F)
    (kernel : ∀ a, f a = 0 ↔ a ∈ P.support) : (fractions P f).IsPointed := by
  apply Subsemiring.isPointed_def.mpr
  rintro x ⟨a, ha, b, hb, hb0, hx⟩ ⟨c, hc, d, hd, hd0, hy⟩
  have hzero : f (a*d + c*b) = 0 := by
    rw [map_add, map_mul, map_mul, ← hx, ← hy]
    ring
  have hn := (Subsemiring.mem_support.mp ((kernel _).mp hzero)).2
  have hn' : -(a*d) ∈ P := by simpa using P.add_mem hn (P.mul_mem hc hb)
  have he := (kernel (a*d)).mpr (Subsemiring.mem_support.mpr ⟨P.mul_mem ha hd, hn'⟩)
  rw [map_mul, ← hx] at he
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hd0)).resolve_right hb0

theorem fractions_spanning (P : Subsemiring A) (hp : P.IsOrdering) (f : A →+* F)
    (all : ∀ x : F, ∃ a b : A, f b ≠ 0 ∧ x * f b = f a) :
    (fractions P f).IsSpanning := by
  apply Subsemiring.isSpanning_def.mpr
  intro x
  obtain ⟨a, b, hb, hx⟩ := all x
  have hs : b*b ∈ P := hp.isPreordering.mul_self_mem b
  have hb' : f (b*b) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hb
  have hx' : x * f (b*b) = f (a*b) := by rw [map_mul, map_mul, ← mul_assoc, hx]
  rcases Subsemiring.isSpanning_def.mp hp.isSpanning (a*b) with h | h
  · exact Or.inl ⟨_, h, _, hs, hb', hx'⟩
  · exact Or.inr ⟨_, h, _, hs, hb', by rw [neg_mul, hx', map_neg]⟩

variable [Algebra ℚ A]

/-- Lemma `bounds` in the form needed here. Each generator has its own pair
of rational coefficients. No uniform bound on the family is required. -/
def TestBounds (s : Set A) : Prop :=
  ∀ x ∈ s, ∃ a b : ℚ, 0 < b ∧
    IsSumSq (algebraMap ℚ A a + algebraMap ℚ A b * x) ∧
    IsSumSq (algebraMap ℚ A a - algebraMap ℚ A b * x)

section Ordered
variable [LinearOrder F] [IsOrderedRing F] (f : A →+* F)

omit [Algebra ℚ A] in
theorem map_sos_nonneg {z : A} (hz : IsSumSq z) : 0 ≤ f z := by
  induction hz with
  | zero => rw [map_zero]
  | sq_add x _ ih =>
    rw [map_add, map_mul]
    exact add_nonneg (mul_self_nonneg _) ih

/-- Rational bound in every ordered field image of a test. -/
theorem image_bound (x : A) (a b : ℚ) (hb : 0 < b)
    (hp : IsSumSq (algebraMap ℚ A a + algebraMap ℚ A b * x))
    (hm : IsSumSq (algebraMap ℚ A a - algebraMap ℚ A b * x)) :
    |f x| ≤ ((a/b : ℚ) : F) := by
  have hp' := map_sos_nonneg f hp
  have hm' := map_sos_nonneg f hm
  rw [map_add, map_mul, f.map_rat_algebraMap, f.map_rat_algebraMap] at hp'
  rw [map_sub, map_mul, f.map_rat_algebraMap, f.map_rat_algebraMap] at hm'
  have hb' : (0 : F) < (b : F) := Rat.cast_pos.mpr hb
  have h : |(b : F) * f x| ≤ (a : F) :=
    abs_le.mpr ⟨neg_le_iff_add_nonneg'.mpr hp', sub_nonneg.mp hm'⟩
  rw [Rat.cast_div, le_div_iff₀ hb', mul_comm, ← abs_of_pos hb', ← abs_mul]
  exact h

open ArchimedeanClass in
theorem finite_image (s : Set A) (hgen : Algebra.adjoin ℚ s = ⊤)
    (hbound : TestBounds s) (x : A) : 0 ≤ mk (f x) := by
  have hx : x ∈ Algebra.adjoin ℚ s := by rw [hgen]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨a, b, hb, hp, hm⟩ := hbound y hy
    exact (mk_ratCast_nonneg (a/b)).trans
      (mk_le_mk_of_abs ((image_bound f y a b hb hp hm).trans (le_abs_self _)))
  | algebraMap r =>
    rw [f.map_rat_algebraMap]
    exact mk_ratCast_nonneg r
  | add a b _ _ ha hb =>
    rw [map_add]
    exact (le_min ha hb).trans (min_le_mk_add ..)
  | mul a b _ _ ha hb =>
    rw [map_mul, mk_mul]
    exact add_nonneg ha hb

/-- Standard part of the image on the entire generated algebra. -/
noncomputable def standardCharacter (s : Set A) (hgen : Algebra.adjoin ℚ s = ⊤)
    (hbound : TestBounds s) : A →+* ℝ where
  toFun x := ArchimedeanClass.stdPart (f x)
  map_zero' := by rw [map_zero, ArchimedeanClass.stdPart_zero]
  map_one' := by rw [map_one, ArchimedeanClass.stdPart_one]
  map_add' x y := by
    rw [map_add]
    exact ArchimedeanClass.stdPart_add (finite_image f s hgen hbound x)
      (finite_image f s hgen hbound y)
  map_mul' x y := by
    rw [map_mul]
    exact ArchimedeanClass.stdPart_mul (finite_image f s hgen hbound x)
      (finite_image f s hgen hbound y)

end Ordered

/-- Order a fraction field using the positive fractions, then take standard part. -/
theorem character_of_fractions (s : Set A) (hgen : Algebra.adjoin ℚ s = ⊤)
    (hbound : TestBounds s) (P : Subsemiring A) (hp : P.IsOrdering) (f : A →+* F)
    (kernel : ∀ a, f a = 0 ↔ a ∈ P.support)
    (all : ∀ x : F, ∃ a b : A, f b ≠ 0 ∧ x * f b = f a) : Nonempty (A →+* ℝ) := by
  classical
  have ht := fractions_pointed P f kernel
  have hs := fractions_spanning P hp f all
  let : LinearOrder F := LinearOrder.ofAddSubmonoid ht hs
  let : IsOrderedRing F := IsOrderedRing.ofSubsemiring (S := fractions P f) ht
  exact ⟨standardCharacter f s hgen hbound⟩

/-- Proposition `choice` from Lemmas `proper` and `bounds`, for an arbitrary
commutative rational algebra generated by a possibly infinite set. -/
theorem real_character (s : Set A) (hgen : Algebra.adjoin ℚ s = ⊤)
    (hproper : ¬ IsSumSq (-1 : A)) (hbound : TestBounds s) :
    Nonempty (A →+* ℝ) := by
  obtain ⟨P, hm⟩ := maximal_preordering hproper
  have hp := ordering_of_maximal hm
  let I := P.supportIdeal hp.isSpanning
  let : I.IsPrime := hp.isPrime_supportIdeal
  let D := A ⧸ I
  let E := FractionRing D
  let f : A →+* E := (algebraMap D E).comp (Ideal.Quotient.mk I)
  apply character_of_fractions s hgen hbound P hp f
  · intro a
    change algebraMap D E (Ideal.Quotient.mk I a) = 0 ↔ a ∈ I
    rw [← map_zero (algebraMap D E), (IsFractionRing.injective D E).eq_iff,
      Ideal.Quotient.eq_zero_iff_mem]
  intro z
  obtain ⟨a, b, hb, he⟩ := IsFractionRing.div_surjective D z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) b
  have hy : f y ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors (algebraMap D E) (IsFractionRing.injective D E) hb
  exact ⟨x, y, hy, (eq_div_iff hy).mp he.symm⟩

theorem real_character_iff (s : Set A) (hgen : Algebra.adjoin ℚ s = ⊤)
    (hbound : TestBounds s) : Nonempty (A →+* ℝ) ↔ ¬ IsSumSq (-1 : A) := by
  refine ⟨?_, fun h => real_character s hgen h hbound⟩
  rintro ⟨χ⟩ h
  have hn := map_sos_nonneg χ h
  rw [map_neg, map_one] at hn
  exact (not_lt.mpr hn) (neg_lt_zero.mpr zero_lt_one)

end Nilsson.Character

#print axioms Nilsson.Character.ordering_of_maximal
#print axioms Nilsson.Character.finite_image
#print axioms Nilsson.Character.real_character
#print axioms Nilsson.Character.real_character_iff
