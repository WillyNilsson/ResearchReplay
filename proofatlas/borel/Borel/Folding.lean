import Borel.Duality
import Borel.Repair
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Folding an invariant charge over a tiling

The grid is specified by a family of permitted motions sending a measurable
base tile onto a partition of the ambient space. Bounded sets meet only
finitely many tiles. For the paper these are integer translations of the
half-open unit cube. The null-set input from the Borel Ruziewicz theorem
is isolated as `NoConcentration`, with normalization on the base tile.
-/

open Set Function
open scoped Classical
noncomputable section

namespace BorelRepair

variable {X K : Type*} [MeasurableSpace X] {G : Motions X}
  {Y Q : Set X} {Bdd : Set X → Prop}

/-- Tiling data and the assumptions on the invariant exceptional set. -/
structure Grid (G : Motions X) (Y Q : Set X) (Bdd : Set X → Prop) (K : Type*) where
  shift : K → X → X
  base : K
  zero : shift base = id
  allow : ∀ i, G.allow (shift i)
  hY : MeasurableSet Y
  hQ : MeasurableSet Q
  stable : ∀ {g}, G.allow g → ∀ x, g x ∈ Y ↔ x ∈ Y
  covers : ∀ x : X, ∃ i, x ∈ shift i '' Q
  unique : ∀ ⦃i j x⦄, x ∈ shift i '' Q → x ∈ shift j '' Q → i = j
  finite : ∀ E, Bdd E → ∃ s : Finset K, ∀ i x, x ∈ E → x ∈ shift i '' Q → i ∈ s
  bounded_image : ∀ {g E}, G.allow g → Bdd E → Bdd (g '' E)

/-- The external null-set input. The charge is real-valued on bounded sets.
Values assigned on other sets are unused. For a half-open unit cube the
closed cube has positive mass by finite additivity and monotonicity, so
rescaling to the normalization of the cited theorem is possible. -/
def NoConcentration (G : Motions X) (Y Q : Set X) (Bdd : Set X → Prop) : Prop :=
  ¬∃ ν : Set X → ℝ, ν Q = 1 ∧ ν (Y ∩ Q) = 1 ∧
    (∀ E, Bdd E → MeasurableSet E → 0 ≤ ν E) ∧
    (∀ E F, Bdd E → Bdd F → MeasurableSet E → MeasurableSet F →
      Disjoint E F → ν (E ∪ F) = ν E + ν F) ∧
    ∀ g, G.allow g → ∀ E, Bdd E → MeasurableSet E → ν (g '' E) = ν E

namespace Grid

/-- The extension from separation is defined on all subsets of the base
tile's exceptional set. Motion invariance is required only on measurable
subsets whose images stay inside that set. -/
private structure Mean (G : Motions X) (U : Set X) where
  μ : Set X → ℝ
  unit : μ U = 1
  nonneg : ∀ E, 0 ≤ μ E
  add : ∀ E F, Disjoint E F → μ (E ∪ F) = μ E + μ F
  inv : ∀ g, G.allow g → ∀ E, MeasurableSet E → E ⊆ U → g '' E ⊆ U → μ E = μ (g '' E)

variable (T : Grid G Y Q Bdd K) (m : Mean G (Y ∩ Q))

private theorem Mean.empty : m.μ ∅ = 0 := by
  have he := m.add ∅ ∅ (by simp)
  rw [union_empty] at he
  exact (add_eq_left.mp he.symm)

private theorem Mean.split (D : Set X) (s : Finset K) (P : K → Set X)
    (hc : ∀ x ∈ D, ∃ i ∈ s, x ∈ P i)
    (hu : ∀ ⦃i j x⦄, x ∈ P i → x ∈ P j → i = j) :
    m.μ D = ∑ i ∈ s, m.μ (D ∩ P i) := by
  induction s using Finset.induction_on generalizing D with
  | empty =>
    have hD : D = ∅ := Set.eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨i, hi, _⟩ := hc x hx
      exact Finset.notMem_empty i hi
    rw [hD, m.empty, Finset.sum_empty]
  | @insert j s hj ih =>
    have hs : ∀ x ∈ D \ P j, ∃ i ∈ s, x ∈ P i := by
      rintro x ⟨hx, hxj⟩
      obtain ⟨i, hi, hx'⟩ := hc x hx
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact (hxj hx').elim
      · exact ⟨i, hi, hx'⟩
    have e : (D ∩ P j) ∪ (D \ P j) = D := by
      ext x
      simp only [mem_union, mem_diff, mem_inter_iff]
      tauto
    have he := m.add (D ∩ P j) (D \ P j)
      (disjoint_left.mpr fun _ h h' => h'.2 h.2)
    rw [e, ih _ hs] at he
    rw [he, Finset.sum_insert hj]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    ext x
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
      ⟨⟨h.1, fun h' => hj ((hu h.2 h') ▸ hi)⟩, h.2⟩⟩

private def slice (E : Set X) (i : K) : Set X := (Y ∩ Q) ∩ T.shift i ⁻¹' E

private def fold (E : Set X) : ℝ := ∑ᶠ i, m.μ (T.slice E i)

private def Hits (E : Set X) (s : Finset K) : Prop :=
  ∀ i x, x ∈ E → x ∈ T.shift i '' Q → i ∈ s

private theorem fold_fin {E : Set X} {s : Finset K} (hs : T.Hits E s) :
    T.fold m E = ∑ i ∈ s, m.μ (T.slice E i) := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  by_contra h
  have he : T.slice E i = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    exact h (hs i _ hx.2 ⟨x, hx.1.2, rfl⟩)
  exact hi ((congrArg m.μ he).trans m.empty)

private theorem fold_unit {E : Set X} (hl : Y ∩ Q ⊆ E) (hr : E ⊆ Q) :
    T.fold m E = 1 := by
  have hs : T.Hits E {T.base} := by
    intro i x hx hi
    exact Finset.mem_singleton.mpr (T.unique hi (show x ∈ T.shift T.base '' Q by
      rw [T.zero, image_id]
      exact hr hx))
  have he : T.slice E T.base = Y ∩ Q := by
    rw [slice, T.zero, preimage_id, inter_eq_left.mpr hl]
  rw [T.fold_fin m hs, Finset.sum_singleton, he, m.unit]

private theorem fold_add {E F : Set X} (hb : Bdd E) (hc : Bdd F) (hd : Disjoint E F) :
    T.fold m (E ∪ F) = T.fold m E + T.fold m F := by
  obtain ⟨s, hs⟩ := T.finite E hb
  obtain ⟨t, ht⟩ := T.finite F hc
  have e : T.Hits E (s ∪ t) := fun i x hx hi => Finset.mem_union_left _ (hs i x hx hi)
  have f : T.Hits F (s ∪ t) := fun i x hx hi => Finset.mem_union_right _ (ht i x hx hi)
  have u : T.Hits (E ∪ F) (s ∪ t) := fun i x hx hi =>
    hx.elim (fun h => e i x h hi) (fun h => f i x h hi)
  rw [T.fold_fin m u, T.fold_fin m e, T.fold_fin m f, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have eq : T.slice (E ∪ F) i = T.slice E i ∪ T.slice F i := by
    rw [slice, preimage_union, inter_union_distrib_left]
    rfl
  rw [eq]
  exact m.add _ _ (disjoint_left.mpr fun _ h k => disjoint_left.mp hd h.2 k.2)

private def part (E : Set X) (g : X → X) (i j : K) : Set X :=
  T.slice E i ∩ (g ∘ T.shift i) ⁻¹' (T.shift j '' Q)

private theorem double {E : Set X} {g : X → X} {s t : Finset K}
    (hs : T.Hits E s) (ht : T.Hits (g '' E) t) :
    T.fold m E = ∑ i ∈ s, ∑ j ∈ t, m.μ (T.part E g i j) := by
  rw [T.fold_fin m hs]
  apply Finset.sum_congr rfl
  intro i _
  apply m.split (T.slice E i) t (fun j => (g ∘ T.shift i) ⁻¹' (T.shift j '' Q))
  · intro x hx
    obtain ⟨j, hj⟩ := T.covers (g (T.shift i x))
    exact ⟨j, ht j _ ⟨_, hx.2, rfl⟩ hj, hj⟩
  · exact fun _ _ _ a b => T.unique a b

private theorem part_eq {E : Set X} {g h : X → X}
    (hE : MeasurableSet E) (hg : G.allow g) (hl : LeftInverse h g)
    (hr : RightInverse h g) (i j : K) :
    m.μ (T.part E g i j) = m.μ (T.part (g '' E) h j i) := by
  obtain ⟨v, hv, hvl, hvr⟩ := G.inv (T.allow j)
  let w := v ∘ g ∘ T.shift i
  have hw : G.allow w := G.mul hv (G.mul hg (T.allow i))
  have ew (x : X) : T.shift j (w x) = g (T.shift i x) := hvr _
  have ep : w '' T.part E g i j = T.part (g '' E) h j i := by
    ext y
    constructor
    · rintro ⟨x, ⟨⟨⟨hY, hQ⟩, hx⟩, hd⟩, rfl⟩
      have hwQ : w x ∈ Q := by
        obtain ⟨z, hz, he⟩ := hd
        have ez : w x = z := hvl.injective ((ew x).trans he.symm)
        exact ez.symm ▸ hz
      exact ⟨⟨⟨(T.stable hw x).mpr hY, hwQ⟩, T.shift i x, hx, (ew x).symm⟩,
        x, hQ, by simp only [comp_apply, ew, hl _]⟩
    · rintro ⟨⟨⟨hY, hQ⟩, a, ha, he⟩, x, hx, hxi⟩
      have hgx : g (T.shift i x) = T.shift j y := (congrArg g hxi).trans (hr _)
      have ex : w x = y := hvl.injective ((ew x).trans hgx)
      have hxY := (T.stable hw x).mp (show w x ∈ Y from ex.symm ▸ hY)
      have hxE : T.shift i x ∈ E := by
        rw [hl.injective (hgx.trans he.symm)]
        exact ha
      exact ⟨x, ⟨⟨⟨hxY, hx⟩, hxE⟩, y, hQ, hgx.symm⟩, ex⟩
  have hm : MeasurableSet (T.part E g i j) :=
    ((T.hY.inter T.hQ).inter (hE.preimage (G.measurable (T.allow i)))).inter
      ((Motions.image (T.allow j) T.hQ).preimage (G.measurable (G.mul hg (T.allow i))))
  rw [← ep]
  exact m.inv w hw _ hm (fun _ hx => hx.1.1) (by rw [ep]; exact fun _ hx => hx.1.1)

private theorem fold_inv {E : Set X} {g : X → X} (hg : G.allow g) (hb : Bdd E)
    (hE : MeasurableSet E) : T.fold m (g '' E) = T.fold m E := by
  obtain ⟨h, _, hl, hr⟩ := G.inv hg
  obtain ⟨s, hs⟩ := T.finite E hb
  obtain ⟨t, ht⟩ := T.finite _ (T.bounded_image hg hb)
  have he : T.Hits (h '' (g '' E)) s := by
    rw [Set.image_image]
    simp only [hl _, image_id']
    exact hs
  rw [T.double m ht he, T.double m hs ht, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => (T.part_eq m hE hg hl hr i j).symm

/-- Each arrow represents one permitted partial move on the base exceptional set. -/
private structure Arrow (G : Motions X) (U : Set X) where
  src : Set X
  g : X → X
  allow : G.allow g
  borel : MeasurableSet src
  dom : src ⊆ U
  ran : g '' src ⊆ U

private def src {U : Set X} (a : Arrow G U) : Set U := Subtype.val ⁻¹' a.src

private def dst {U : Set X} (a : Arrow G U) : Set U := Subtype.val ⁻¹' (a.g '' a.src)

private theorem reverse_pair {U : Set X} (a : Arrow G U) :
    ∃ b : Arrow G U, src b = dst a ∧ dst b = src a := by
  obtain ⟨h, hh, hl, _⟩ := G.inv a.allow
  have e : h '' (a.g '' a.src) = a.src := by
    rw [image_image]
    simp only [hl _, image_id']
  refine ⟨⟨_, h, hh, Motions.image a.allow a.borel, a.ran, e.symm ▸ a.dom⟩, rfl, ?_⟩
  exact congrArg (fun E => Subtype.val ⁻¹' E : Set X → Set U) e

private def toMean {U : Set X} (μ : Set U → ℝ)
    (hp : BorelDuality.Charge (src (G := G) (U := U)) dst μ) : Mean G U where
  μ E := μ (Subtype.val ⁻¹' E)
  unit := by
    have hu : (Subtype.val : U → X) ⁻¹' U = univ :=
      eq_univ_of_forall (fun x => x.property)
    rw [hu]
    exact hp.1
  nonneg E := hp.2.1 _
  add E F hd := hp.2.2.1 _ _ (disjoint_left.mpr fun _ a b => disjoint_left.mp hd a b)
  inv g hg E hE hs ht := hp.2.2.2 ⟨E, g, hg, hE, hs, ht⟩

include T in
private theorem no_charge (hn : NoConcentration G Y Q Bdd) :
    ¬∃ μ, BorelDuality.Charge (src (G := G) (U := Y ∩ Q)) dst μ := by
  rintro ⟨μ, hμ⟩
  let M := toMean μ hμ
  exact hn ⟨T.fold M, T.fold_unit M inter_subset_right (Subset.refl _),
    T.fold_unit M (Subset.refl _) inter_subset_right,
    fun _ _ _ => finsum_nonneg fun _ => M.nonneg _,
    fun _ _ hE hF _ _ hd => T.fold_add M hE hF hd,
    fun _ hg _ hE hmeas => T.fold_inv M hg hE hmeas⟩

include T in
/-- The motion list is finite. At every point in the base exceptional set
the number of departing arrows strictly exceeds the number of arriving ones. -/
theorem imbalance (hn : NoConcentration G Y Q Bdd) :
    ∃ (D : ℕ) (E : Fin D → Set X) (g : Fin D → X → X),
      (∀ j, G.allow (g j)) ∧ (∀ j, MeasurableSet (E j)) ∧
      (∀ j, E j ⊆ Y ∩ Q) ∧ (∀ j, g j '' E j ⊆ Y ∩ Q) ∧
      ∀ x ∈ Y ∩ Q,
        (Finset.univ.filter (fun j => x ∈ g j '' E j)).card <
        (Finset.univ.filter (fun j => x ∈ E j)).card := by
  obtain ⟨D, a, ha⟩ := BorelDuality.finite_imbalance _ _ reverse_pair (T.no_charge hn)
  exact ⟨D, fun j => (a j).src, fun j => (a j).g, fun j => (a j).allow,
    fun j => (a j).borel, fun j => (a j).dom, fun j => (a j).ran, fun x hx => ha ⟨x, hx⟩⟩

end Grid
end BorelRepair

#print axioms BorelRepair.Grid.imbalance
