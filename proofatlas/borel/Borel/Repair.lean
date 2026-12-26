import Mathlib.Data.Finite.Sum
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# Finite measurable pieces and repair of a defect

The measurable space can in particular carry its Borel σ-algebra.
A motion system can be any group of bimeasurable bijections. The conclusion
records actual disjoint finite partitions of the source and target.
-/

open Set Function

namespace BorelRepair

variable {X : Type*} [MeasurableSpace X]

structure Motions (X : Type*) [MeasurableSpace X] where
  allow : (X → X) → Prop
  ident : allow id
  mul : ∀ {g h}, allow g → allow h → allow (g ∘ h)
  measurable : ∀ {g}, allow g → Measurable g
  inv : ∀ {g}, allow g → ∃ h, allow h ∧ LeftInverse h g ∧ RightInverse h g

variable {G : Motions X} {A B C D : Set X} {I J : Type} {f g : X → X}

theorem Motions.image (h : G.allow f) (hA : MeasurableSet A) : MeasurableSet (f '' A) := by
  obtain ⟨u, hu, hl, hr⟩ := G.inv h
  have he : f '' A = u ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact show u (f y) ∈ A from (hl y).symm ▸ hy
    · exact fun hx => ⟨u x, hx, hr x⟩
  rw [he]
  exact hA.preimage (G.measurable hu)

/-- Every point belongs to precisely one piece. Empty pieces are harmless. -/
structure Tiles (A : Set X) (s : I → Set X) : Prop where
  borel : ∀ i, MeasurableSet (s i)
  sub : ∀ i, s i ⊆ A
  covers : ∀ x ∈ A, ∃ i, x ∈ s i
  unique : ∀ ⦃i j x⦄, x ∈ s i → x ∈ s j → i = j

theorem Tiles.unite {s : I → Set X} {t : J → Set X} (hs : Tiles A s) (ht : Tiles B t)
    (hd : Disjoint A B) : Tiles (A ∪ B) (Sum.elim s t) := by
  constructor
  · rintro (i | j)
    · exact hs.borel i
    · exact ht.borel j
  · rintro (i | j)
    · exact fun _ hx => Or.inl (hs.sub i hx)
    · exact fun _ hx => Or.inr (ht.sub j hx)
  · rintro x (hx | hx)
    · obtain ⟨i, hi⟩ := hs.covers x hx
      exact ⟨.inl i, hi⟩
    · obtain ⟨j, hj⟩ := ht.covers x hx
      exact ⟨.inr j, hj⟩
  · rintro (i | j) (k | l) x hx hy
    · exact congrArg Sum.inl (hs.unique hx hy)
    · exact (disjoint_left.mp hd (hs.sub i hx) (ht.sub l hy)).elim
    · exact (disjoint_left.mp hd (hs.sub k hy) (ht.sub j hx)).elim
    · exact congrArg Sum.inr (ht.unique hx hy)

def Equidecomp (G : Motions X) (A B : Set X) : Prop :=
  ∃ (I : Type) (_ : Finite I) (s : I → Set X) (u : I → X → X),
    (∀ i, G.allow (u i)) ∧ Tiles A s ∧ Tiles B (fun i => u i '' s i)

theorem Equidecomp.symm (h : Equidecomp G A B) : Equidecomp G B A := by
  obtain ⟨I, hI, s, u, hu, ha, hb⟩ := h
  choose v hv hl hr using fun i => G.inv (hu i)
  refine ⟨I, hI, _, v, hv, hb, ?_⟩
  have he : (fun i => v i '' (u i '' s i)) = s := by
    funext i
    rw [Set.image_image]
    simp only [hl i _, image_id']
  rw [he]
  exact ha

theorem Equidecomp.unite (h : Equidecomp G A B) (k : Equidecomp G C D)
    (hd : Disjoint A C) (he : Disjoint B D) : Equidecomp G (A ∪ C) (B ∪ D) := by
  obtain ⟨I, hI, s, u, hu, ha, hb⟩ := h
  obtain ⟨J, hJ, t, v, hv, hc, hD⟩ := k
  refine ⟨I ⊕ J, inferInstance, _, Sum.elim u v, ?_, ha.unite hc hd, ?_⟩
  · exact Sum.rec hu hv
  · convert hb.unite hD he using 1
    funext i
    cases i <;> rfl

/-- A map on a set given by finitely many motions on measurable pieces. -/
def Pieces (G : Motions X) (A : Set X) (f : X → X) : Prop :=
  ∃ (I : Type) (_ : Finite I) (s : I → Set X) (u : I → X → X),
    (∀ i, G.allow (u i)) ∧ Tiles A s ∧ ∀ i, EqOn f (u i) (s i)

def Embeds (G : Motions X) (A B : Set X) : Prop :=
  ∃ f, Pieces G A f ∧ MapsTo f A B ∧ InjOn f A

theorem Pieces.restrict (h : Pieces G A f) (hC : MeasurableSet C) (hCA : C ⊆ A) :
    Pieces G C f := by
  obtain ⟨I, hI, s, u, hu, hs, he⟩ := h
  refine ⟨I, hI, fun i => s i ∩ C, u, hu, ?_, fun i x hx => he i hx.1⟩
  refine ⟨fun i => (hs.borel i).inter hC, fun _ _ hx => hx.2, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := hs.covers x (hCA hx)
    exact ⟨i, hi, hx⟩
  · exact fun _ _ _ hx hy => hs.unique hx.1 hy.1

theorem Pieces.image (h : Pieces G A f) : MeasurableSet (f '' A) := by
  obtain ⟨I, hI, s, u, hu, hs, he⟩ := h
  have eq : f '' A = ⋃ i, f '' s i := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, hi⟩ := hs.covers y hy
      exact ⟨i, y, hi, rfl⟩
    · rintro ⟨i, y, hy, rfl⟩
      exact ⟨y, hs.sub i hy, rfl⟩
  rw [eq]
  apply MeasurableSet.iUnion
  intro i
  rw [image_congr (fun _ hx => he i hx)]
  exact Motions.image (hu i) (hs.borel i)

theorem Pieces.onto_image (h : Pieces G A f) (hi : InjOn f A) :
    Equidecomp G A (f '' A) := by
  obtain ⟨I, hI, s, u, hu, hs, he⟩ := h
  refine ⟨I, hI, s, u, hu, hs, ?_⟩
  have eq : (fun i => u i '' s i) = (fun i => f '' s i) :=
    funext fun i => image_congr (fun _ hx => (he i hx).symm)
  rw [eq]
  constructor
  · intro i
    rw [image_congr (fun _ hx => he i hx)]
    exact Motions.image (hu i) (hs.borel i)
  · exact fun i => image_mono (hs.sub i)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi'⟩ := hs.covers x hx
    exact ⟨i, x, hi', rfl⟩
  · rintro i j _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    have := hi (hs.sub j hy) (hs.sub i hx) e
    subst y
    exact hs.unique hx hy

omit [MeasurableSpace X] in
private theorem split_union (h : C ⊆ A) : C ∪ (A \ C) = A := by
  ext x
  exact ⟨fun hx => hx.elim (@h x) And.left,
    fun hx => or_iff_not_imp_left.mpr fun hn => ⟨hx, hn⟩⟩

/-- Countably many image operations define one measurable test. The pieces on
either side are restrictions of the two supplied finite partitions. -/
theorem cantorBernstein (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hf : Embeds G A B) (hg : Embeds G B A) : Equidecomp G A B := by
  obtain ⟨f, pf, mf, jf⟩ := hf
  obtain ⟨g, pg, mg, jg⟩ := hg
  let S : ℕ → Set X := Nat.rec (motive := fun _ => Set X) (A \ g '' B)
    (fun _ s => g '' (f '' s))
  have hs : ∀ n, S n ⊆ A ∧ MeasurableSet (S n) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ h => h.1, ha.diff pg.image⟩
    | succ n ih =>
      have t := (image_mono ih.1 (f := f)).trans mf.image_subset
      exact ⟨(image_mono t).trans mg.image_subset,
        (pg.restrict (pf.restrict ih.2 ih.1).image t).image⟩
  let P := ⋃ n, S n
  have pA : P ⊆ A := iUnion_subset fun n => (hs n).1
  have mp : MeasurableSet P := MeasurableSet.iUnion fun n => (hs n).2
  have fpB : f '' P ⊆ B := (image_mono pA).trans mf.image_subset
  have fix : P = (A \ g '' B) ∪ g '' (f '' P) := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      cases n with
      | zero => exact .inl hn
      | succ n =>
        exact .inr (image_mono (image_mono (subset_iUnion S n)) hn)
    · rintro (hx | ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
      · exact mem_iUnion.mpr ⟨0, hx⟩
      · obtain ⟨n, hn⟩ := mem_iUnion.mp hy
        exact mem_iUnion.mpr ⟨n+1, ⟨f y, ⟨y, hn, rfl⟩, rfl⟩⟩
  have comp : g '' (B \ f '' P) = A \ P := by
    rw [jg.image_diff, inter_eq_self_of_subset_right fpB]
    ext x
    constructor
    · rintro ⟨hx, hn⟩
      refine ⟨mg.image_subset hx, fun hp => ?_⟩
      rw [fix] at hp
      exact hp.elim (fun h => h.2 hx) hn
    · rintro ⟨hx, hn⟩
      rw [fix] at hn
      exact ⟨Classical.byContradiction fun he => hn (.inl ⟨hx, he⟩), fun he => hn (.inr he)⟩
  have h₁ := (pf.restrict mp pA).onto_image (jf.mono pA)
  have h₂ := (pg.restrict (hb.diff (pf.restrict mp pA).image) diff_subset).onto_image
    (jg.mono diff_subset)
  rw [comp] at h₂
  have h := h₁.unite h₂.symm disjoint_sdiff_right disjoint_sdiff_right
  rwa [split_union pA, split_union fpB] at h

/-- Exact repair on a measurable exceptional set. -/
theorem repair {Y : Set X} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hy : MeasurableSet Y) (off : Equidecomp G (A \ Y) (B \ Y))
    (hf : Embeds G (A ∩ Y) (B ∩ Y)) (hg : Embeds G (B ∩ Y) (A ∩ Y)) :
    Equidecomp G A B := by
  have h := cantorBernstein (ha.inter hy) (hb.inter hy) hf hg
  have ds (U : Set X) : Disjoint (U ∩ Y) (U \ Y) :=
    disjoint_left.mpr fun _ hp hn => hn.2 hp.2
  have eq (U : Set X) : (U ∩ Y) ∪ (U \ Y) = U := by
    ext x
    simp only [mem_union, mem_diff, mem_inter_iff]
    tauto
  have done := h.unite off (ds A) (ds B)
  rwa [eq A, eq B] at done

end BorelRepair
#print axioms BorelRepair.repair
