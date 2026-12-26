import Borel.GridCover
import Borel.Balls
import Borel.Saturation

/-!
# Exact Borel repair relative to two mathematical inputs

The input matching may omit a null set. The invariant-charge hypothesis
rules out concentration on a null subset of the base cell. Starting with
these two inputs, the proof constructs actual finite measurable partitions.
-/

open Set Function MeasureTheory Bornology
open scoped Classical

namespace BorelRepair
variable {X K : Type*} [MeasurableSpace X] {G : Motions X}
  {Y Q A B : Set X} {Bdd : Set X → Prop}

/-- In a nonempty exceptional cell the imbalance forces a positive
number of labels. It yields the same target count for every source count. -/
theorem Grid.uniform (T : Grid G Y Q Bdd K) (hn : NoConcentration G Y Q Bdd)
    (hy : Y.Nonempty) :
    ∃ D : ℕ, ∀ m : ℕ, Slots.Reduces (Y ∩ Q) G.allow (Fin m) (Fin D) := by
  obtain ⟨x, hx⟩ := hy
  obtain ⟨i, y, hq, rfl⟩ := T.covers x
  have iy : y ∈ Y ∩ Q := ⟨(T.stable (T.allow i) y).mp hx, hq⟩
  obtain ⟨D, E, g, hg, me, _, ht, hi⟩ := T.imbalance hn
  have nz : 0 < D := by
    have pos := hi y iy
    exact lt_of_le_of_lt (Nat.zero_le _) (pos.trans_le (by
      simpa using (Finset.card_filter_le (s := Finset.univ) (fun j => y ∈ E j))))
  letI : Nonempty (Fin D) := ⟨⟨0, nz⟩⟩
  have inj (j : Fin D) : InjOn (g j) (E j) := by
    obtain ⟨_, _, h, _⟩ := G.inv (hg j)
    exact h.injective.injOn
  obtain ⟨r, hr, tr, ir⟩ := Slots.compress (Y ∩ Q) E g ht
    me (fun j => Motions.image (hg j) (me j)) inj hi
  exact ⟨D, Slots.iterate _ g r hr tr ir G.allow hg G.ident G.mul
    (fun j => G.measurable (hg j))⟩

section Metric

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]

omit [NormedSpace ℝ X] [Nontrivial X] in
/-- Every tile meeting the centre of one of the selected balls fits in
that ball. This proof uses only the grid shifts, with no arbitrary
translation of a possibly non-translation-invariant exceptional set. -/
theorem Grid.place (T : Grid G Y Q Bdd K)
    (iso : ∀ g, G.allow g → Isometry g)
    {D : ℕ} (p : Fin D → X) {ε : ℝ} (hb : ∀ i, Metric.ball (p i) ε ⊆ B)
    (hd : Pairwise fun i j => Disjoint (Metric.ball (p i) ε) (Metric.ball (p j) ε))
    (small : ∀ x ∈ Q, ∀ y ∈ Q, dist x y < ε) : Packs G (Y ∩ Q) (B ∩ Y) D := by
  choose k hk using fun i => T.covers (p i)
  have incl (i : Fin D) : T.shift (k i) '' (Y ∩ Q) ⊆ Metric.ball (p i) ε := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, he⟩ := hk i
    rw [Metric.mem_ball, ← he, (iso _ (T.allow (k i))).dist_eq]
    exact small x hx.2 z hz
  refine ⟨fun i => T.shift (k i), fun i => T.allow _, ?_, ?_⟩
  · intro i x hx
    exact ⟨hb i (incl i ⟨x, hx, rfl⟩), (T.stable (T.allow _) x).mpr hx.1⟩
  · exact fun i j hij => disjoint_of_subset (incl i) (incl j) (hd hij)

/-- The change-of-scale and grid hypotheses, separate from the null-set
and matching inputs. -/
structure Scales (G : Motions X) (Q : Set X) (Bdd : Set X → Prop) where
  e : ℕ → X ≃ᵐ X
  normalize : ∀ n f, G.allow f → G.allow (e n ∘ f ∘ (e n).symm)
  bounded : ∀ n S, Bdd S → Bdd ((e n).symm '' S)
  small : ∀ ε : ℝ, 0 < ε → ∃ n, ∀ x ∈ e n '' Q, ∀ y ∈ e n '' Q, dist x y < ε

theorem Grid.embed (T : Grid G Y Q Bdd K) (S : Scales G Q Bdd)
    (iso : ∀ g, G.allow g → Isometry g)
    (stable : ∀ n x, S.e n x ∈ Y ↔ x ∈ Y)
    (ma : MeasurableSet A) (ba : Bdd A) (ib : (interior B).Nonempty)
    {D : ℕ} (red : ∀ m, Slots.Reduces (Y ∩ Q) G.allow (Fin m) (Fin D)) :
    Embeds G (A ∩ Y) (B ∩ Y) := by
  obtain ⟨ε, hε, p, hb, hd⟩ := pack_balls ib D
  obtain ⟨n, small⟩ := S.small ε hε
  let T' := T.rescale (S.e n) (S.normalize n) (stable n) (S.bounded n)
  obtain ⟨m, hf⟩ := T'.folds ma ba
  have hp := T'.place iso p hb hd small
  have hh := scale (S.e n) (S.normalize n) (red m)
  have eq : S.e n '' Y = Y := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (stable n z).mpr hz
    · intro hx
      refine ⟨(S.e n).symm x, (stable n _).mp ?_, (S.e n).apply_symm_apply x⟩
      rwa [(S.e n).apply_symm_apply]
  rw [Set.image_inter (S.e n).injective, eq] at hh
  exact pack hf hp hh

/-- An abstract upgrade theorem for a countable isometry group. All
quantifiers over null sets are explicit in the charge input. -/
theorem upgrade (μ : Measure X) (T : Grid G ∅ Q Bdd K) (S : Scales G Q Bdd)
    (iso : ∀ g, G.allow g → Isometry g)
    (count : Set.Countable {f | G.allow f})
    (ns : ∀ f, G.allow f → ∀ E, MeasurableSet E → μ E = 0 → μ (f '' E) = 0)
    (nse : ∀ i E, MeasurableSet E → μ E = 0 →
      μ (S.e i '' E) = 0 ∧ μ ((S.e i).symm '' E) = 0)
    (ma : MeasurableSet A) (mb : MeasurableSet B)
    (ba : Bdd A) (bb : Bdd B) (ia : (interior A).Nonempty) (ib : (interior B).Nonempty)
    (initial : OffNull G μ A B)
    (charge : ∀ Y : Set X, MeasurableSet Y → μ Y = 0 → NoConcentration G Y Q Bdd) :
    Equidecomp G A B := by
  obtain ⟨Y, my, ny, inv, st, off⟩ := initial.close count ns S.e nse
  by_cases hn : Y.Nonempty
  · let U : Grid G Y Q Bdd K := { T with hY := my, stable := fun hg => inv _ hg }
    obtain ⟨D, red⟩ := U.uniform (charge Y my ny) hn
    exact repair ma mb my off (U.embed S iso st ma ba ib red) (U.embed S iso st mb bb ia red)
  · simpa [not_nonempty_iff_eq_empty.mp hn] using off

end Metric
end BorelRepair
#print axioms BorelRepair.upgrade
