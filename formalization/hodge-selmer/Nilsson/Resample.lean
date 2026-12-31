module

public import Nilsson.PairSample
import Mathlib.Tactic.FinCases

/-!
# Resampling two coordinates of independent tuples

Split a sample in Lemma 13 into all the fixed vectors and an admissible
ordered pair. The dependent sum records the exact fibers of the restriction,
including their multiplicities when the sampled positions vary.
-/

public section
noncomputable section

namespace Nilsson.Obstruction
open scoped Classical

/-- All indices other than the two distinguished ones. -/
abbrev Other {D : Type*} (a b : D) := {j : D // j ≠ a ∧ j ≠ b}

private def pairIndex {D : Type*} [LinearOrder D] {a b : D} (h : a < b) :
    Other a b ⊕ Fin 2 ≃ D where
  toFun := Sum.elim Subtype.val ![a,b]
  invFun j := if ha : j = a then Sum.inr 0 else
    if hb : j = b then Sum.inr 1 else Sum.inl ⟨j,ha,hb⟩
  left_inv := by
    rintro (j | k)
    · simp [j.property.1, j.property.2]
    · fin_cases k <;> simp [h.ne']
  right_inv := by
    intro j
    by_cases ha : j = a
    · simp [ha]
    by_cases hb : j = b
    · simp [hb, h.ne']
    · simp [ha,hb]

variable {I : Type*} (D W : I → Type*) [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]

/-- One ordered independent tuple in every component. -/
abbrev Sample := ∀ i, {v : D i → W i // LinearIndependent F v}

/-- All untouched components, followed by the remaining vectors at i. -/
abbrev Rest (i : I) (a b : D i) :=
  (∀ k : {k : I // k ≠ i}, {v : D k.val → W k.val // LinearIndependent F v}) ×
  {u : Other a b → W i // LinearIndependent F u}

@[expose] def fixed (i : I) (a b : D i) (z : Rest D W i a b) : Other a b → W i := z.2.val

theorem fixed_independent (i : I) (a b : D i) (z : Rest D W i a b) :
    LinearIndependent F (fixed D W i a b z) := z.2.property

variable [DecidableEq I] [∀ i, LinearOrder (D i)]
  (i : I) (a b : D i) (hab : a < b)

private def extractPair (hab : a < b) (s : Sample D W) : PairSpace (fixed D W i a b) :=
  ⟨⟨fun k => s k.val, ⟨(s i).val ∘ Subtype.val, (s i).property.comp _ Subtype.val_injective⟩⟩,
    ⟨((s i).val a, (s i).val b), by
      unfold IndependentPair
      apply (linearIndependent_equiv' (f := (s i).val) (pairIndex hab) ?_).mpr (s i).property
      funext j
      rcases j with j | j
      · rfl
      · fin_cases j <;> rfl⟩⟩

private def insertPair (hab : a < b) (z : Rest D W i a b)
    (p : {p : W i × W i // IndependentPair (fixed D W i a b z) p}) : Sample D W :=
  (Equiv.piSplitAt i (fun k => {v : D k → W k // LinearIndependent F v})).symm
    (⟨Sum.elim (fixed D W i a b z) ![p.val.1,p.val.2] ∘ (pairIndex hab).symm,
      (show LinearIndependent F (Sum.elim (fixed D W i a b z) ![p.val.1,p.val.2])
        from p.property).comp _ (pairIndex hab).symm.injective⟩, z.1)

section Insert
variable (z : Rest D W i a b)
  (p : {p : W i × W i // IndependentPair (fixed D W i a b z) p})

private lemma insert_at (j : D i) :
    (insertPair D W i a b hab z p i).val j =
      Sum.elim (fixed D W i a b z) ![p.val.1,p.val.2] ((pairIndex hab).symm j) := by
  simp [insertPair, Equiv.piSplitAt]

private lemma insert_a : (insertPair D W i a b hab z p i).val a = p.val.1 := by
  rw [insert_at]
  simp [pairIndex]

private lemma insert_b : (insertPair D W i a b hab z p i).val b = p.val.2 := by
  rw [insert_at]
  simp [pairIndex, hab.ne']

private lemma insert_other (j : D i) (hja : j ≠ a) (hjb : j ≠ b) :
    (insertPair D W i a b hab z p i).val j = fixed D W i a b z ⟨j,hja,hjb⟩ := by
  rw [insert_at]
  simp [pairIndex, hja, hjb]

private lemma insert_component (k : I) (hk : k ≠ i) :
    insertPair D W i a b hab z p k = z.1 ⟨k,hk⟩ := by
  simp [insertPair, Equiv.piSplitAt, hk]

end Insert

private lemma space_ext {E J Z : Type*} [AddCommGroup E] [Module F E] {u : Z → J → E}
    {x y : PairSpace u} (hz : x.1 = y.1) (hp : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨x,p⟩
  rcases y with ⟨y,q⟩
  change x = y at hz
  subst y
  exact congrArg (Sigma.mk x) (Subtype.ext hp)

/-- Exact reindexing at a distinguished ordered pair of positions. -/
def splitPair (hab : a < b) : Sample D W ≃ PairSpace (fixed D W i a b) where
  toFun := extractPair D W i a b hab
  invFun w := insertPair D W i a b hab w.1 w.2
  left_inv s := by
    funext k
    by_cases hk : k = i
    · subst k
      apply Subtype.ext
      funext j
      by_cases hja : j = a
      · subst j
        rw [insert_a]; rfl
      by_cases hjb : j = b
      · subst j
        rw [insert_b]; rfl
      rw [insert_other _ _ _ _ _ _ _ _ _ hja hjb]
      rfl
    · exact insert_component D W i a b hab (extractPair D W i a b hab s).1
        (extractPair D W i a b hab s).2 k hk
  right_inv w := by
    apply space_ext
    · apply Prod.ext
      · funext k
        exact insert_component D W i a b hab w.1 w.2 k.val k.property
      · apply Subtype.ext
        funext j
        exact insert_other D W i a b hab w.1 w.2 j.val j.property.1 j.property.2
    · exact Prod.ext (insert_a D W i a b hab w.1 w.2) (insert_b D W i a b hab w.1 w.2)

variable (z : Rest D W i a b)
  (p : {p : W i × W i // IndependentPair (fixed D W i a b z) p})

@[simp] theorem splitPair_symm_a :
    ((splitPair D W i a b hab).symm ⟨z,p⟩ i).val a = p.val.1 :=
  insert_a D W i a b hab z p

@[simp] theorem splitPair_symm_b :
    ((splitPair D W i a b hab).symm ⟨z,p⟩ i).val b = p.val.2 :=
  insert_b D W i a b hab z p

@[simp] theorem splitPair_symm_other (j : D i) (hja : j ≠ a) (hjb : j ≠ b) :
    ((splitPair D W i a b hab).symm ⟨z,p⟩ i).val j = fixed D W i a b z ⟨j,hja,hjb⟩ :=
  insert_other D W i a b hab z p j hja hjb

@[simp] theorem splitPair_symm_component (k : I) (hk : k ≠ i) (j : D k) :
    ((splitPair D W i a b hab).symm ⟨z,p⟩ k).val j = (z.1 ⟨k,hk⟩).val j :=
  congrArg (fun t => t.val j) (insert_component D W i a b hab z p k hk)

end Nilsson.Obstruction

