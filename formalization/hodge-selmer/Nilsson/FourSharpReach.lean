module

public import Nilsson.FourSharpLayout

/-!
# Exact charge spectrum of the raw tensor calculus

This is a statement about attainable weights, allowing every raw
input with the requisite labelled slots. It does not assert that
every such raw input is a Hodge tensor.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp.Lattice.Data

open Finset
open scoped Classical

variable {I : Type} [Fintype I] {J K : Type*} [Field K]
    (A : Data I J) (r : ℕ) (P D : Letter I → Letter I → K)

/-- A witness is any tensor with a nonzero component of weight dm.
Its free slot count can be arbitrary. -/
def Reaches (m : X I) :=
  ∃ (U : Type) (_ : Fintype U) (T : Tensor K (Letter I) U) (x : U → Letter I),
    Generated (A.Raw K id r) P D T ∧ T x ≠ 0 ∧ weight (axis id) x = A.d • m

variable {A r P D}

theorem Reaches.add {m n : X I} (h : A.Reaches r P D m) (g : A.Reaches r P D n) :
    A.Reaches r P D (m+n) := by
  obtain ⟨U,hu,T,x,ht,hx,he⟩ := h
  obtain ⟨V,hv,S,y,hs,hy,hf⟩ := g
  refine ⟨U ⊕ V,inferInstance,tensor T S,Sum.elim x y,.prod ht hs,mul_ne_zero hx hy,?_⟩
  rw [weight,Fintype.sum_sum_type]
  change weight (axis id) x + weight (axis id) y = _
  rw [he,hf,smul_add]

theorem realize {a : Counts I} (h : A.Build a) : A.Reaches r P D (charge a) := by
  induction h with
  | start j a fixed k pad =>
    let x := word A.d a k
    refine ⟨Slots A.d a k,inferInstance,point K x,x,?_,by simp [point],?_⟩
    · apply Generated.start
      intro y hy
      have he : y = x := by by_contra hn; exact hy (ite_eq_right hn)
      subst y
      exact Or.inr ⟨j,A.slots fixed pad⟩
    exact weight_amount id x A.d a (layout_amount A.d a k)
  | pair b =>
    refine ⟨Empty,inferInstance,(fun _ => 1),Empty.elim,.scalar 1,one_ne_zero,?_⟩
    have he : charge (neutral b) = 0 := by ext i; simp [neutral,charge]
    simp [weight,he]
  | prod _ _ ha hb =>
    rw [charge_add]
    exact ha.add hb
  | contract b _ ha =>
    rwa [charge_neutral] at ha

theorem spectrum (hr : r < A.d) (hd : Even A.d) (hs : ∀ j, Even (A.rank j))
    (hp : Neutral (axis (id : Letter I → _)) P)
    (hq : Neutral (axis (id : Letter I → _)) D) (m : X I) :
    A.Reaches r P D m ↔ m ∈ A.Y := by
  constructor
  · rintro ⟨U,hu,T,x,h,hx,he⟩
    have ht : Generated (A.Inputs K (axis id) r) P D T := by
      apply h.weaken
      intro W _ B hB y hy
      rcases hB y hy with h'|⟨j,hj⟩
      · exact Or.inl h'
      exact Or.inr ⟨j,A.layout id y (by omega) hj⟩
    have hh := obstruction hr (axis_slot id) hp hq ht x hx
    rwa [he,A.scaled_iff (by omega)] at hh
  intro h
  have he : A.Reaches r P D (charge (positive m)) := realize (upper hd hs h)
  rwa [charge_positive] at he

end Nilsson.FourSharp.Lattice.Data

#print axioms Nilsson.FourSharp.Lattice.Data.realize
#print axioms Nilsson.FourSharp.Lattice.Data.spectrum
