import Scale.Boundary

/-! Cone each face from a chosen vertex of that face. The formula below
works on formal (possibly incomplete) flags, so no orientation choices
or dimension casts are needed. -/
namespace Scale.Parity
open Finset
variable {k : ℕ}

structure Data (k : ℕ) where
  color : Point k → Fin k
  label : Point k → ℕ
  apex : Faces k (Point k)
  inside : ∀ a I, Within a I (apex a I)
  unique : ∀ a I x, Within a I x → color x = color (apex a I) →
    label x = label (apex a I)

namespace Data
variable (D : Data k)

def eval : ℕ → Cochain → Faces k F
  | 0, f, a, I => f {D.label (D.apex a I)}
  | n+1, f, a, I =>
    bd (eval n (cone (D.label (D.apex a I)) f)) a I

theorem eval_add (n : ℕ) (f g : Cochain) :
    D.eval n (f+g) = D.eval n f + D.eval n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    funext a I
    rw [eval,cone_add,ih,bd_add]
    rfl

theorem stokes (n : ℕ) (f : Cochain) :
    D.eval (n+1) (cob f) = bd (D.eval n f) := by
  induction n generalizing f with
  | zero =>
    funext a I
    rw [eval,cone_cob,eval_add,bd_add]
    simp only [eval,cob_singleton,bd_const,add_zero]
  | succ n ih =>
    funext a I
    rw [eval,cone_cob,eval_add,bd_add,ih,bd_twice,add_zero]

theorem support {n : ℕ} {a : Point k} {I : Axes k} {f : Cochain}
    (h : D.eval n f a I ≠ 0) :
    ∃ V : Finset (Point k), (∀ x ∈ V, Within a I x) ∧
      V.card ≤ (V.image D.color).card ∧ f (V.image D.label) ≠ 0 := by
  classical
  induction n generalizing a I f with
  | zero =>
    refine ⟨{D.apex a I},?_,by simp,?_⟩
    · simpa using D.inside a I
    simpa [eval] using h
  | succ n ih =>
    let v := D.apex a I
    rw [eval] at h
    obtain ⟨i,hi,hu⟩ := bd_pick h
    have hh : ∃ V : Finset (Point k), (∀ x ∈ V, Within a I x) ∧
        V.card ≤ (V.image D.color).card ∧
        cone (D.label v) f (V.image D.label) ≠ 0 := by
      rcases hu with hl|hr
      · obtain ⟨V,hV,hc,hf⟩ := ih hl
        exact ⟨V,fun x hx ↦ within_lower (hV x hx),hc,hf⟩
      obtain ⟨V,hV,hc,hf⟩ := ih hr
      exact ⟨V,fun x hx ↦ within_upper hi (hV x hx),hc,hf⟩
    obtain ⟨V,hV,hc,hf⟩ := hh
    have miss : D.label v ∉ V.image D.label := by
      intro hr
      exact hf (if_pos hr)
    have miss' : D.color v ∉ V.image D.color := by
      intro hr
      obtain ⟨x,hx,he⟩ := mem_image.mp hr
      exact miss (mem_image.mpr ⟨x,hx,D.unique a I x (hV x hx) he⟩)
    refine ⟨insert v V,?_,?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|e
      · exact D.inside _ _
      exact hV _ e
    · rw [image_insert,card_insert_of_notMem miss']
      exact (card_insert_le _ _).trans (Nat.add_le_add_right hc 1)
    rw [image_insert]
    exact (by rw [cone,if_neg miss] at hf; exact hf)

theorem local_eq {n : ℕ} {a : Point k} {I : Axes k} {f g : Cochain}
    (h : ∀ V : Finset (Point k), (∀ x ∈ V, Within a I x) →
      f (V.image D.label) = g (V.image D.label)) :
    D.eval n f a I = D.eval n g a I := by
  apply cancel
  change (D.eval n f + D.eval n g) a I = 0
  rw [← eval_add]
  by_contra he
  obtain ⟨V,hV,_,hf⟩ := D.support he
  exact hf (by rw [Pi.add_apply, h V hV,twice])

theorem top_zero (a : Point k) (I : Axes k) :
    D.eval k (full k) a I = 0 := by
  by_contra he
  obtain ⟨V,_,hc,hf⟩ := D.support he
  have b : (V.image D.label).card ≤ k := by
    refine card_image_le.trans (hc.trans ?_)
    simpa using card_le_univ (V.image D.color)
  have miss : V.image D.label ≠ range (k+1) := by
    intro ee
    rw [ee,card_range] at b
    omega
  exact hf (by simp [full,miss])

end Data
end Scale.Parity
