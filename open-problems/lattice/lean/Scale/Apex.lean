import Scale.Stokes
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Powerset

/-! Finding an apex for each unit face by counting Hamming tails. -/
namespace Scale
open Finset
variable {k L : ℕ}

/-- The binomial tail ∑_{j>L} (k choose j). -/
def tail (k L : ℕ) :=
  (univ.filter fun A : Finset (Fin k) ↦ L < A.card).card

namespace Parity

def distant (L : ℕ) (u : Axes k) :=
  univ.filter fun v : Axes k ↦ L < (symmDiff u v).card

theorem distant_bound (L : ℕ) (u : Axes k) :
    (distant L u).card ≤ tail k L := by
  rw [← card_image_of_injective (distant L u) (symmDiff_right_injective u)]
  apply card_le_card
  intro t ht
  obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩

theorem one_label (small : 2*k*tail k L < 2^k)
    (col : Axes k → Fin k) (lab : Axes k → ℕ)
    (near : ∀ u v, col u=col v → (symmDiff u v).card ≤ L → lab u=lab v) :
    ∃ u, ∀ v, col v=col u → lab v=lab u := by
  by_contra! h
  let pieces (i : Fin k) := univ.filter fun u ↦ col u=i
  have size (i : Fin k) : (pieces i).card ≤ 2*tail k L := by
    by_cases hem : (pieces i).Nonempty
    · obtain ⟨u,hu⟩ := hem
      obtain ⟨v,hc,hl⟩ := h u
      have sub : pieces i ⊆ distant L u ∪ distant L v := by
        intro w hw
        have h₁ := (mem_filter.mp hu).2
        have h₂ := (mem_filter.mp hw).2
        by_cases h₃ : (symmDiff u w).card ≤ L
        · apply mem_union_right
          apply mem_filter.mpr
          refine ⟨mem_univ _,?_⟩
          by_contra! h₄
          exact hl ((near v w (hc.trans (h₁.trans h₂.symm)) h₄).trans
            (near u w (h₁.trans h₂.symm) h₃).symm)
        exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,Nat.lt_of_not_ge h₃⟩)
      rw [two_mul]
      exact (card_le_card sub).trans
        ((card_union_le _ _).trans (Nat.add_le_add (distant_bound _ _) (distant_bound _ _)))
    rw [not_nonempty_iff_eq_empty.mp hem,card_empty]
    omega
  have all : (univ : Finset (Axes k)) ⊆ univ.biUnion pieces := by
    intro w _
    exact mem_biUnion.mpr ⟨col w,mem_univ _,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hi := (card_le_card all).trans
    (card_biUnion_le.trans (sum_le_sum (fun i _ ↦ size i)))
  simp [Axes,Fintype.card_finset] at hi
  exact small.not_ge (by rwa [mul_comm 2, mul_assoc])

def corner (a : Point k) (I u : Axes k) : Point k :=
  fun i ↦ if i∈I ∧ i∈u then a i+1 else a i

theorem corner_within (a : Point k) (I u : Axes k) : Within a I (corner a I u) := by
  intro i
  unfold corner
  split
  · rename_i h; exact .inr ⟨h.1,rfl⟩
  exact .inl rfl

theorem corner_all {a x : Point k} {I : Axes k} (h : Within a I x) :
    ∃ u, corner a I u = x := by
  refine ⟨univ.filter (fun i ↦ x i ≠ a i),?_⟩
  funext i
  rcases h i with he|⟨hi,he⟩
  · simp [corner,he]
  simp [corner,hi,he]

theorem corner_change (a : Point k) (I u v : Axes k) :
    rho (corner a I u) (corner a I v) ≤ (symmDiff u v).card := by
  calc
    _ ≤ ∑ j : Fin k, if j ∈ symmDiff u v then 1 else 0 := by
      apply sum_le_sum
      intro j _
      by_cases hj : j∈I <;> by_cases hu : j∈u <;> by_cases hv : j∈v <;>
        simp [corner,hj,hu,hv,mem_symmDiff]
    _ = _ := by rw [← sum_filter,filter_mem_eq_inter]; simp

theorem choose_apex (small : 2*k*tail k L < 2^k)
    (col : Point k → Fin k) (lab : Point k → ℕ)
    (near : ∀ u v, col u=col v → rho u v ≤ L → lab u=lab v)
    (a : Point k) (I : Axes k) :
    ∃ y, Within a I y ∧ ∀ x, Within a I x → col x=col y → lab x=lab y := by
  obtain ⟨u,hu⟩ := one_label small (fun z ↦ col (corner a I z)) (fun z ↦ lab (corner a I z))
    (fun z w hc hz ↦ near _ _ hc ((corner_change _ _ z w).trans hz))
  refine ⟨corner a I u, corner_within a I u, ?_⟩
  intro x hx
  obtain ⟨v,rfl⟩ := corner_all hx
  exact hu v

end Parity
end Scale
