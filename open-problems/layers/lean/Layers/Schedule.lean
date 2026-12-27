import Layers.Blocks

/-!
# An obstruction from commutation of iterated limits

The next lemmas apply to any real-valued kernel on finite arrays, without
a triangle inequality. Commutation propagates a common bound at all
coupled leaves to the order in which the first array is sampled in full
before starting the second.
-/
noncomputable section
open Set Filter
namespace Layers

abbrev Law := Ultrafilter ArrayOfWords
abbrev Kernel := ArrayOfWords → ArrayOfWords → ℝ

def Below (D : Kernel) (F G : Law) (r : ℝ) : Prop :=
  ∀ s > r, ∀ᶠ i in F, ∀ᶠ j in G, D i j < s

def Switch (D : Kernel) : Prop := ∀ (F G : Law) (r : ℝ), Below D F G r → Below D G F r

variable {D : Kernel} {F G : Law} {r : ℝ}

theorem Couple.bound {R : ArrayOfWords → ArrayOfWords → Prop} (h : Couple R F G)
    (hs : Switch D) (hr : ∀ i j, R i j → D i j ≤ r) : Below D F G r := by
  induction h with
  | leaf hh => exact fun _ ht ↦ (hr _ _ hh).trans_lt ht
  | left ha _ ih =>
    intro s ht
    exact ha.mono (fun n hn ↦ ih n hn s ht)
  | right ha _ ih =>
    apply hs
    intro s ht
    exact ha.mono (fun n hn ↦ hs _ _ _ (ih n hn) s ht)

theorem dichotomy (k : ℕ) (hs : Switch D)
    (hr : ∀ x y, Block k 0 x → Block k 0 y → gap x y ≤ 1 → D x y ≤ r) :
    ∀ s > r, ∃ x y, Block k 0 x ∧ Block k 0 y ∧ gap x y = k ∧ D x y < s := by
  intro s ht
  have hh := (aligned k 0).bound hs
    (r := r) (fun x y he ↦ hr _ _ he.block1 he.block2 he.near)
  obtain ⟨x, hx, hx'⟩ := ((hh s ht).and (separated k)).exists
  obtain ⟨y, hy, hx0, hy0, he⟩ := (hx.and hx').exists
  exact ⟨x,y,hx0,hy0,he,hy⟩

end Layers
