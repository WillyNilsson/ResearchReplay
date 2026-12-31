-- Module: DualPartitions
-- Formalizes the combinatorial core of Section 9 ("All possible pairs at a fixed order").
-- This is the realizable length-pairs semigroup. Pairs are added coordinatewise in ℕ × ℕ.
-- The admissible generators are (h,1) and (1,h) for 1 ≤ h ≤ d.
-- The ring-theoretic input (ideals with exactly h minimal generators, the bundle
-- construction of §8) is NOT formalized here. Only the semigroup statement is proved.
--
-- Remark on the minimal number of summands: it is NOT min(r,t) in general.
-- Mixed orientations can use fewer summands, e.g. (2,1)+(1,2) = (3,3) for d = 2.
-- This is proved below as `mixed_fewer`. What is true and proved here:
--   * every realizing list has length ≤ min(r,t);
--   * when t ≤ r ≤ d*t, exactly t summands of the first orientation (h,1) suffice.
-- The sharp unrestricted minimum is not formalized.
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace DualPartitions

/-- Admissible generators: (h,1) or (1,h) with 1 ≤ h ≤ d. -/
def Gen (d : ℕ) (p : ℕ × ℕ) : Prop :=
  ∃ h : ℕ, 1 ≤ h ∧ h ≤ d ∧ (p = (h, 1) ∨ p = (1, h))

/-- (r,t) is a finite (List) sum of admissible generators. -/
def Realizable (d r t : ℕ) : Prop :=
  ∃ L : List (ℕ × ℕ), (∀ p ∈ L, Gen d p) ∧ L.sum = (r, t)

lemma bounds (d : ℕ) (hd : 1 ≤ d) : ∀ L : List (ℕ × ℕ), (∀ p ∈ L, Gen d p) →
    L.sum.1 ≤ d * L.sum.2 ∧ L.sum.2 ≤ d * L.sum.1 ∧
      L.length ≤ L.sum.1 ∧ L.length ≤ L.sum.2
  | [], _ => by simp
  | p :: L, hL => by
    have ih := bounds d hd L (fun q hq => hL q (by simp [hq]))
    obtain ⟨h, h1, h2, hp⟩ := hL p (by simp)
    rw [List.sum_cons, List.length_cons]
    generalize L.sum = s at ih ⊢
    obtain ⟨a, b⟩ := s
    obtain ⟨i1, i2, i3, i4⟩ := ih
    dsimp only at i1 i2 i3 i4
    rcases hp with rfl | rfl
    · rw [Prod.mk_add_mk]
      dsimp only
      refine ⟨by nlinarith, by nlinarith, by omega, by omega⟩
    · rw [Prod.mk_add_mk]
      dsimp only
      refine ⟨by nlinarith, by nlinarith, by omega, by omega⟩

-- Scope: when t ≤ r ≤ d*t, there is a list of exactly t generators of the first
-- orientation (h,1), 1 ≤ h ≤ d, summing to (r,t). This is the partition of r into
-- t parts, each between 1 and d, built explicitly by induction.
theorem first_orientation (d : ℕ) (hd : 1 ≤ d) : ∀ t r : ℕ, t ≤ r → r ≤ d * t →
    ∃ L : List (ℕ × ℕ), (∀ p ∈ L, ∃ h, 1 ≤ h ∧ h ≤ d ∧ p = (h, 1)) ∧
      L.length = t ∧ L.sum = (r, t)
  | 0, r, _, h2 => by
    have : r = 0 := by simpa using h2
    subst this
    exact ⟨[], by simp, rfl, by rw [List.sum_nil]; rfl⟩
  | t + 1, r, h1, h2 => by
    have hm : d * (t + 1) = d * t + d := by ring
    have ht : t ≤ d * t := by nlinarith
    rw [hm] at h2
    obtain ⟨L, hL, hlen, hsum⟩ :=
      first_orientation d hd t (r - min d (r - t)) (by omega) (by omega)
    refine ⟨(min d (r - t), 1) :: L, ?_, by simp [hlen], ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with hp | hp
      · exact ⟨min d (r - t), by omega, by omega, hp⟩
      · exact hL p hp
    · rw [List.sum_cons, hsum, Prod.mk_add_mk, Prod.mk.injEq]
      constructor <;> omega

lemma sum_map_swap (L : List (ℕ × ℕ)) : (L.map Prod.swap).sum = L.sum.swap := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [List.map_cons, List.sum_cons, List.sum_cons, ih]
    ext <;> simp

-- Scope: main semigroup characterization of Section 9. For d ≥ 1, (r,t) is a List sum
-- of generators (h,1),(1,h) with 1 ≤ h ≤ d iff r ≤ d*t and t ≤ d*r.
theorem realizable_iff (d : ℕ) (hd : 1 ≤ d) (r t : ℕ) :
    Realizable d r t ↔ r ≤ d * t ∧ t ≤ d * r := by
  constructor
  · rintro ⟨L, hL, hs⟩
    have := bounds d hd L hL
    rw [hs] at this
    exact ⟨this.1, this.2.1⟩
  · rintro ⟨h1, h2⟩
    rcases le_total t r with h | h
    · obtain ⟨L, hL, -, hs⟩ := first_orientation d hd t r h h1
      exact ⟨L, fun p hp => by
        obtain ⟨k, k1, k2, rfl⟩ := hL p hp
        exact ⟨k, k1, k2, Or.inl rfl⟩, hs⟩
    · obtain ⟨L, hL, -, hs⟩ := first_orientation d hd r t h h2
      refine ⟨L.map Prod.swap, ?_, by rw [sum_map_swap, hs]; rfl⟩
      intro p hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨k, k1, k2, rfl⟩ := hL q hq
      exact ⟨k, k1, k2, Or.inr rfl⟩

-- Scope: any realizing list has at most min(r,t) summands.
-- Each generator adds at least 1 to both coordinates.
theorem length_le_min (d : ℕ) (hd : 1 ≤ d) (r t : ℕ) (L : List (ℕ × ℕ))
    (hL : ∀ p ∈ L, Gen d p) (hs : L.sum = (r, t)) : L.length ≤ min r t := by
  have := bounds d hd L hL
  rw [hs] at this
  exact le_min this.2.2.1 this.2.2.2

-- Scope: mixed orientations can use strictly fewer than min(r,t) summands.
-- Hence "minimal number = min(r,t)" is false in general.
theorem mixed_fewer :
    ∃ L : List (ℕ × ℕ), (∀ p ∈ L, Gen 2 p) ∧ L.sum = (3, 3) ∧ L.length < min 3 3 := by
  refine ⟨[(2, 1), (1, 2)], ?_, rfl, by decide⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨2, by norm_num, le_rfl, Or.inl rfl⟩
  · exact ⟨2, by norm_num, le_rfl, Or.inr rfl⟩

end DualPartitions

#print axioms DualPartitions.realizable_iff
#print axioms DualPartitions.first_orientation
#print axioms DualPartitions.length_le_min
#print axioms DualPartitions.mixed_fewer
