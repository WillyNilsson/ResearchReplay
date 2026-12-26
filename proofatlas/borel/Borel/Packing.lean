import Borel.Slots
import Borel.Repair

/-!
# Turning labels into disjoint physical cells

A finite partition lets us move the source into labelled copies of a single
measurable set. A disjoint family of translates in the target absorbs the
output labels. No cancellation of copies is assumed.
-/

open Set Function

namespace BorelRepair

variable {X : Type*} [MeasurableSpace X]
variable {A B C : Set X} {G : Motions X} {m D : ℕ}

def Folds (G : Motions X) (A C : Set X) (m : ℕ) : Prop :=
  ∃ (s : Fin m → Set X) (v : Fin m → X → X),
    Tiles A s ∧ (∀ i, G.allow (v i)) ∧ ∀ i, MapsTo (v i) (s i) C

def Packs (G : Motions X) (C B : Set X) (D : ℕ) : Prop :=
  ∃ w : Fin D → X → X, (∀ j, G.allow (w j)) ∧ (∀ j, MapsTo (w j) C B) ∧
    ∀ i j, i ≠ j → Disjoint (w i '' C) (w j '' C)

/-- Unlabel a routed injection. Each final piece uses a source motion, a routing
motion and a destination motion, in this order. -/
theorem pack (hf : Folds G A C m) (hp : Packs G C B D)
    (red : Slots.Reduces C G.allow (Fin m) (Fin D)) : Embeds G A B := by
  classical
  obtain ⟨s, v, hs, hv, tv⟩ := hf
  obtain ⟨w, hw, tw, dw⟩ := hp
  obtain ⟨L, _, u, r, hu, _, hr, tr, ir⟩ := red
  let I := Fin m × (Fin D × L)
  let t (i : I) := s i.1 ∩ (v i.1 ⁻¹' {x | r i.1 x = i.2})
  let move (i : I) := w i.2.1 ∘ u i.2.2 ∘ v i.1
  have ht : Tiles A t := by
    refine ⟨fun i => (hs.borel _).inter ((hr i.1 i.2).preimage (G.measurable (hv _))),
      fun i x hx => hs.sub _ hx.1, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi⟩ := hs.covers x hx
      exact ⟨(i, r i (v i x)), hi, rfl⟩
    · rintro ⟨a, k⟩ ⟨b, l⟩ x hx hy
      obtain rfl : a = b := hs.unique hx.1 hy.1
      have hk : r a (v a x) = k := hx.2
      have hl : r a (v a x) = l := hy.2
      rw [hk.symm, hl.symm]
  let f (x : X) := if h : x ∈ A then move (ht.covers x h).choose x else x
  have eq (i : I) : EqOn f (move i) (t i) := by
    intro x hx
    have ha := ht.sub i hx
    simp only [f, dif_pos ha, ht.unique (ht.covers x ha).choose_spec hx]
  have step (i : I) (x : X) (hx : x ∈ t i) :
      Slots.realize u r (i.1, v i.1 x) = (i.2.1, u i.2.2 (v i.1 x)) := by
    have key : r i.1 (v i.1 x) = i.2 := hx.2
    simp [Slots.realize, key]
  have into (i : I) (x : X) (hx : x ∈ t i) : u i.2.2 (v i.1 x) ∈ C := by
    have ht' := tr (x := (i.1, v i.1 x)) ⟨mem_univ _, tv i.1 hx.1⟩
    rw [step i x hx] at ht'
    exact ht'.2
  refine ⟨f, ⟨I, inferInstance, t, move,
    fun i => G.mul (hw _) (G.mul (hu _) (hv _)), ht, eq⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := ht.covers x hx
    rw [eq i hi]
    exact tw _ (into i x hi)
  · intro x hx y hy he
    obtain ⟨i, hi⟩ := ht.covers x hx
    obtain ⟨j, hj⟩ := ht.covers y hy
    rw [eq i hi, eq j hj] at he
    change w i.2.1 (u i.2.2 (v i.1 x)) = w j.2.1 (u j.2.2 (v j.1 y)) at he
    have same : i.2.1 = j.2.1 := by
      by_contra hn
      exact disjoint_left.mp (dw _ _ hn) ⟨_, into i x hi, he⟩ ⟨_, into j y hj, rfl⟩
    rw [same] at he
    obtain ⟨_, _, lw, _⟩ := G.inv (hw j.2.1)
    have hstep : Slots.realize u r (i.1, v i.1 x) =
        Slots.realize u r (j.1, v j.1 y) := by
      rw [step i x hi, step j y hj]
      exact Prod.ext same (lw.injective he)
    have hin := ir ⟨mem_univ _, tv _ hi.1⟩ ⟨mem_univ _, tv _ hj.1⟩ hstep
    obtain ⟨a, b⟩ := Prod.mk.inj hin
    rw [a] at b
    obtain ⟨_, _, lv, _⟩ := G.inv (hv j.1)
    exact lv.injective b

end BorelRepair
#print axioms BorelRepair.pack
