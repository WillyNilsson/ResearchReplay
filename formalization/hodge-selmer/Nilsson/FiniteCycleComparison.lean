module

public import Nilsson.FiniteCycleRanks

/-!
# First differing index and defect test in ranks.tex

The coefficient sequence p records only invariant dimensions for
the complementary object. The assumptions use the same p for the
two degrees, with p(0) = 1.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle

open scoped Classical
attribute [local instance] Sectors.groups Sectors.mods EvenData.groups EvenData.mods

variable {p R D E : ℕ → ℕ} {a s v w : ℕ} {B : Prop}

/-- Input over the splitting field K for the parameter-field
projected numerical groups. In odd degree I indexes symplectic
pairs. The vanishing part of dimension v is itself symplectic. -/
inductive Section (K : Type*) [Field K] [CharZero K] (p : ℕ → ℕ)
    (v s : ℕ) (R : ℕ → ℕ) : ℕ → Prop
  | orth (I : Type) [Fintype I] (dim : Fintype.card I = v+s)
      (data : ∀ t, EvenData K I p t)
      (reflection : ∀ t i, ((data t).C i).Full)
      (rank : ∀ t, R t = (data t).S.rank) : Section K p v s R 1
  | symp (I : Type) [Fintype I] (dim : 2*Fintype.card I = v+s)
      (parity : Even v) (data : ∀ t, OddData K I p t)
      (rank : ∀ t, R t = (data t).S.rank) : Section K p v s R 2

variable {K : Type*} [Field K] [CharZero K]

theorem Section.series (d : Section K p v s R a) :
    (a = 1 ∨ a = 2) ∧ a ∣ v ∧ a ∣ s ∧ ∀ t, R t = cut p ((v+s)/a) t := by
  cases d with
  | orth I dim data reflection rank =>
    refine ⟨Or.inl rfl,one_dvd _,one_dvd _,fun t => ?_⟩
    rw [rank,(data t).full (reflection t),dim,Nat.div_one]
  | symp I dim parity data rank =>
    obtain ⟨k,hk⟩ := parity
    refine ⟨Or.inr rfl,⟨k,by omega⟩,⟨Fintype.card I-k,by omega⟩,fun t => ?_⟩
    rw [rank,(data t).rank,← dim,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

/-- A witness of the first difference, its exact size, and the test
at the index determined by v alone. -/
def Difference (D E : ℕ → ℕ) (t t₀ : ℕ) (B : Prop) : Prop :=
  IsLeast {j : ℕ | 1 ≤ j ∧ E j ≠ D j} t ∧ E t = D t + 1 ∧
  E t₀ = D t₀ + (if B then 1 else 0)

theorem first (hp : p 0 = 1) {N M u : ℕ} (hm : N < M) (hu : u ≤ N)
    (hb : B ↔ u = N)
    (d : ∀ t, D t = cut p N t) (e : ∀ t, E t = cut p M t) :
    Difference D E (N+1) (u+1) B := by
  have he : E (N+1) = D (N+1)+1 := by rw [e,d,cut_diff p hp hm]
  have ha (j) (hj : j ≤ N) : E j = D j := by rw [e,d,cut_agree p hm.le hj]
  refine ⟨⟨⟨by omega,by omega⟩,?_⟩,he,?_⟩
  · rintro j ⟨_,hne⟩
    by_contra hn
    exact hne (ha j (by omega))
  split
  next h => rw [hb.mp h,he]
  next h =>
    have hn := mt hb.mpr h
    rw [ha (u+1) (by omega),add_zero]

/-- Theorem finite. The identification of the defect-zero case with
B(X) comes from the two-slot theory, before any rank comparison. -/
theorem finite (hp : p 0 = 1) (hw : v < w) (hb : B ↔ s = 0)
    (d : Section K p v s D a) (e : Section K p w s E a) :
    Difference D E ((v+s)/a+1) (v/a+1) B := by
  obtain ⟨ha,hv,hs,hd⟩ := d.series
  obtain ⟨_,hw',_,he⟩ := e.series
  refine first (u:=v/a) hp ?_ ?_ ?_ hd he
  · rcases ha with rfl|rfl <;> omega
  · exact Nat.div_le_div_right (Nat.le_add_right _ _)
  · rw [hb]
    rcases ha with rfl|rfl <;> omega

theorem Difference.test {t t₀ : ℕ} (h : Difference D E t t₀ B) :
    (E t₀ > D t₀ ↔ B) ∧ (E t₀ - D t₀ = if B then 1 else 0) := by
  rw [h.2.2]
  split <;> simp_all

theorem geometric {I J : Type} [Fintype I] [Fintype J] {u : ℕ}
    (hp : p 0 = 1) (hs : s ≤ u) (hv : 3*u < v) (hw : 2*(v+1) < w) (hb : B ↔ s = 0)
    (hi : Fintype.card I = v+s) (hj : Fintype.card J = w+s)
    (d : EvenData K I p (v+1)) (e : EvenData K J p (v+1))
    (supportD : ∀ i, Nontrivial (d.Q i) → v+1 ≤ i.1.val + u ∧ v+1 ≤ i.2.val + u)
    (supportE : ∀ i, Nontrivial (e.Q i) → v+1 ≤ i.1.val + u ∧ v+1 ≤ i.2.val + u) :
    e.S.rank = d.S.rank + (if B then 1 else 0) := by
  rw [d.geometric u supportD (Or.inl (by omega)),e.geometric u supportE (Or.inr (by omega)),
    hi,hj]
  split
  next h =>
    rw [hb.mp h,add_zero,add_zero,cut_diff p hp (by omega)]
  next h =>
    have hn := mt hb.mpr h
    rw [cut_agree p (show v+s ≤ w+s by omega) (by omega),add_zero]

end Nilsson.FiniteCycle

#print axioms Nilsson.FiniteCycle.Section.series
#print axioms Nilsson.FiniteCycle.finite
#print axioms Nilsson.FiniteCycle.Difference.test
#print axioms Nilsson.FiniteCycle.geometric
