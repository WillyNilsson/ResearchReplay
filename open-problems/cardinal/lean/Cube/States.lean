import Cube.ChannelList

/-! States in an integer one-norm ball are invariant under all dyadic updates. -/

namespace Cube.Rounding

open Finset

noncomputable section

def symmetric (B : ℕ) : Finset ℤ :=
  (range (B+1)).image (fun n : ℕ => (n : ℤ)) ∪ (range (B+1)).image (fun n : ℕ => -(n : ℤ))

theorem mem_symmetric {B : ℕ} {x : ℤ} (hx : x.natAbs ≤ B) : x ∈ symmetric B := by
  have hn := mem_range.mpr (Nat.lt_succ_iff.mpr hx)
  rcases Int.natAbs_eq_iff.mp (rfl : x.natAbs = x.natAbs) with h | h
  · exact mem_union_left _ (mem_image.mpr ⟨_, hn, h.symm⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨_, hn, h.symm⟩)

def states (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) : Finset (Grid ι) :=
  let B := Fintype.card ι * k
  (Fintype.piFinset (fun _ : ι => symmetric B)).filter fun x => length x ≤ B

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[simp] theorem mem_states {x : Grid ι} {k : ℕ} :
    x ∈ states ι k ↔ length x ≤ Fintype.card ι * k := by
  unfold states
  simp only [mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  exact mem_symmetric ((single_le_sum (f := fun j => (x j).natAbs)
    (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h)

theorem states_stable (ι : Type*) [Fintype ι] [DecidableEq ι] (r : ℕ)
    (hr : (2 ^ Fintype.card ι)^2 ≤ Fintype.card ι * r^2) :
    Stable (states ι (r+3)) (directions ι) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro a ha
    have hu := length_subperm (List.singleton_sublist.mpr ha).subperm r hr
    rw [List.sum_singleton] at hu
    exact mem_states.mpr (hu.trans (Nat.mul_le_mul_left _ (by omega)))
  · intro x hx s hs
    have hx' := mem_states.mp hx
    have hu := length_subperm hs r hr
    have ht := length_add x s.sum
    have he := length_half (x+s.sum)
    apply mem_states.mpr
    simp only [Nat.mul_succ] at *
    omega

end
end Cube.Rounding
