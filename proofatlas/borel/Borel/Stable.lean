import Borel.Euclidean

/-!
# Stabilization, pointwise balance, and additive invariants

A common auxiliary ball removes the interior hypotheses for the stable
problem. It cancels algebraically in any abelian group. An indicator
identity obtained before applying a valuation is pointwise on the entire
ambient space, including every null set.
-/

open Set Function MeasureTheory Bornology Metric
open scoped Classical

namespace BorelRepair
variable {d : ℕ} [NeZero d] {A B : Set (Space d)}

/-- Both sets can be arbitrarily thin. The auxiliary ball may be taken to
have unit radius, with the same centre on both sides. -/
theorem stable (gmp : MeasurableInput d) (rigid : RigidityInput d)
    (ma : MeasurableSet A) (mb : MeasurableSet B)
    (ba : IsBounded A) (bb : IsBounded B) (v : volume A = volume B) :
    ∃ z : Space d, Disjoint A (ball z 1) ∧ Disjoint B (ball z 1) ∧
      Equidecomp (properMotions (Space d)) (A ∪ ball z 1) (B ∪ ball z 1) := by
  obtain ⟨R, hR⟩ := (ba.union bb).exists_norm_le
  obtain ⟨z, hz⟩ := NormedSpace.exists_lt_norm ℝ (Space d) (R+1)
  have dis : Disjoint (A ∪ B) (ball z 1) := by
    refine disjoint_left.mpr fun x hx hxz => ?_
    have ht := dist_triangle 0 x z
    rw [dist_zero_left, dist_zero_left] at ht
    exact hz.not_ge (ht.trans (add_le_add (hR x hx) (mem_ball.mp hxz).le))
  have da : Disjoint A (ball z 1) := disjoint_of_subset_left subset_union_left dis
  have db : Disjoint B (ball z 1) := disjoint_of_subset_left subset_union_right dis
  have mz : MeasurableSet (ball z 1) := isOpen_ball.measurableSet
  have point : z ∈ interior (ball z 1) := by
    rw [isOpen_ball.interior_eq]
    exact mem_ball_self zero_lt_one
  refine ⟨z, da, db, euclidean gmp rigid _ _ (ma.union mz) (mb.union mz)
    (ba.union isBounded_ball) (bb.union isBounded_ball)
    ⟨z, interior_mono subset_union_right point⟩ ⟨z, interior_mono subset_union_right point⟩ ?_⟩
  rw [measure_union da mz, measure_union db mz, v]

section Pieces
variable {X : Type*} [MeasurableSpace X] {C : Set X} {I : Type} [Fintype I] {s : I → Set X}

/-- Pointwise partition identity, including on the complement. -/
theorem Tiles.count (h : Tiles C s) (x : X) :
    ∑ i, (s i).indicator (fun _ => (1:ℤ)) x = C.indicator (fun _ => (1:ℤ)) x := by
  by_cases hx : x ∈ C
  · obtain ⟨i, hi⟩ := h.covers x hx
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
      indicator_of_mem hi, indicator_of_mem hx]
    exact fun j _ hji => indicator_of_notMem (fun hj => hji (h.unique hj hi)) _
  · rw [indicator_of_notMem hx]
    exact Finset.sum_eq_zero fun j _ => indicator_of_notMem (fun hj => hx (h.sub j hj)) _

end Pieces

/-- A pointwise zero-sum imbalance can be written as a finite sum of
transport differences. This version allows moves to depend on A and B. -/
theorem indicator_transfer (gmp : MeasurableInput d) (rigid : RigidityInput d)
    (ma : MeasurableSet A) (mb : MeasurableSet B)
    (ba : IsBounded A) (bb : IsBounded B) (v : volume A = volume B) :
    ∃ (I : Type) (_ : Fintype I) (s : I → Set (Space d)) (g : I → Space d → Space d),
      (∀ i, MeasurableSet (s i) ∧ IsBounded (s i)) ∧
      (∀ i, (properMotions (Space d)).allow (g i)) ∧
      ∀ x, A.indicator (fun _ => (1:ℤ)) x - B.indicator (fun _ => (1:ℤ)) x =
        ∑ i, ((s i).indicator (fun _ => (1:ℤ)) x -
          (g i '' s i).indicator (fun _ => (1:ℤ)) x) := by
  obtain ⟨z, da, db, I, hI, s, g, hg, ha, hb⟩ := stable gmp rigid ma mb ba bb v
  letI := Fintype.ofFinite I
  refine ⟨I, inferInstance, s, g, fun i => ⟨ha.borel i,
    (ba.union isBounded_ball).subset (ha.sub i)⟩, hg, fun x => ?_⟩
  have t := hb.count x
  rw [Finset.sum_sub_distrib, ha.count, t, indicator_union_of_disjoint da,
    indicator_union_of_disjoint db, add_sub_add_right_eq_sub]

section Valuation
variable {V : Type*} [AddCommGroup V]

/-- An additive invariant may have either sign or take values in a group
with no order or topology at all. Only bounded Borel sets are tested. -/
structure Valuation (d : ℕ) (V : Type*) [AddCommGroup V] where
  val : Set (Space d) → V
  add : ∀ U W, MeasurableSet U → MeasurableSet W → IsBounded U → IsBounded W →
    Disjoint U W → val (U ∪ W) = val U + val W
  inv : ∀ f, (properMotions (Space d)).allow f → ∀ U, MeasurableSet U → IsBounded U →
    val (f '' U) = val U

variable {I : Type} [Fintype I] {s : I → Set (Space d)}
omit [NeZero d] in
theorem Valuation.sum (q : Valuation d V) (hs : Tiles A s) (ba : IsBounded A) :
    q.val A = ∑ i, q.val (s i) := by
  have sum' (t : Finset I) : q.val (⋃ i ∈ t, s i) = ∑ i ∈ t, q.val (s i) := by
    induction t using Finset.induction_on with
    | empty =>
      have h := q.add ∅ ∅ MeasurableSet.empty MeasurableSet.empty
        isBounded_empty isBounded_empty (by simp)
      rw [union_empty] at h
      simpa using add_eq_left.mp h.symm
    | @insert j t hj ih =>
      have hd : Disjoint (s j) (⋃ i ∈ t, s i) := by
        refine disjoint_left.mpr fun x hx he => ?_
        obtain ⟨i, hi, hx'⟩ := mem_iUnion₂.mp he
        exact hj ((hs.unique hx' hx) ▸ hi)
      have ht : (⋃ i ∈ t, s i) ⊆ A := iUnion₂_subset fun i _ => hs.sub i
      rw [Finset.sum_insert hj, Finset.set_biUnion_insert, q.add _ _ (hs.borel _)
        (t.measurableSet_biUnion fun i _ => hs.borel i)
        (ba.subset (hs.sub _)) (ba.subset ht) hd, ih]
  have cover : (⋃ i ∈ (Finset.univ : Finset I), s i) = A := by
    ext x
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion]
    exact ⟨fun ⟨i, hx⟩ => hs.sub i hx, hs.covers x⟩
  simpa only [cover] using sum' Finset.univ

/-- No positivity, regularity, or interior hypothesis on the two arguments. -/
theorem Valuation.equal (q : Valuation d V) (gmp : MeasurableInput d)
    (rigid : RigidityInput d) (ma : MeasurableSet A) (mb : MeasurableSet B)
    (ba : IsBounded A) (bb : IsBounded B) (v : volume A = volume B) : q.val A = q.val B := by
  obtain ⟨z, da, db, I, hI, s, g, hg, ha, hb⟩ := stable gmp rigid ma mb ba bb v
  letI := Fintype.ofFinite I
  have mz : MeasurableSet (ball z 1) := isOpen_ball.measurableSet
  apply add_right_cancel (b := q.val (ball z 1))
  rw [← q.add _ _ ma mz ba isBounded_ball da, ← q.add _ _ mb mz bb isBounded_ball db,
    q.sum ha (ba.union isBounded_ball), q.sum hb (bb.union isBounded_ball)]
  exact Finset.sum_congr rfl fun i _ =>
    (q.inv _ (hg i) _ (ha.borel i) ((ba.union isBounded_ball).subset (ha.sub i))).symm

end Valuation
end BorelRepair
#print axioms BorelRepair.indicator_transfer
#print axioms BorelRepair.Valuation.equal
