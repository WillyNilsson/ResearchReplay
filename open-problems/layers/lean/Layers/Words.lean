import Layers.Coupling
import Layers.Rows

/-!
# Alternating words of unequal lengths

Choose alternately until a word is exhausted, then finish the other.
The inequalities below keep track of the exact one-sided information
needed at exhaustion.
-/
noncomputable section
open Set Filter
namespace Layers

structure Twine (n m c : ℕ) (x y : Word) : Prop where
  len1 : x.length = n
  len2 : y.length = m
  above1 : ∀ a ∈ x, c < a
  above2 : ∀ a ∈ y, c < a
  left (s : ℕ) : count x s < n → count y s ≤ count x s
  right (s : ℕ) : count y s < m → count x s ≤ count y s + 1

variable {n m c a : ℕ} {x y : Word}

theorem count_cons (a : ℕ) (x : Word) (s : ℕ) (h : a ≤ s) :
    count (a::x) s = count x s + 1 := by simp [count,h]

theorem above_cons (ha : c < a) (hx : ∀ b ∈ x, a < b) : ∀ b ∈ a::x, c < b := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | h
  · exact ha
  · exact ha.trans (hx b h)

theorem Twine.add (h : Twine m n a y x) (ha : c < a) : Twine (n+1) m c (a::x) y := by
  refine ⟨congrArg Nat.succ h.len2, h.len1, above_cons ha h.above2,
    fun b hb ↦ ha.trans (h.above1 b hb), ?_, ?_⟩
  · intro s
    by_cases has : a ≤ s
    · rw [count_cons a x s has]
      exact fun he ↦ h.right s (by omega)
    · rw [count_zero (w := y) (s := s)
        (fun b hb ↦ (lt_of_not_ge has).trans (h.above1 b hb))]
      omega
  · intro s
    by_cases has : a ≤ s
    · rw [count_cons a x s has]
      exact fun he ↦ Nat.add_le_add_right (h.left s he) 1
    · rw [count_zero (above_cons (lt_of_not_ge has) h.above2)]
      omega

theorem Twine.cap (h : Twine n m c x y) {t : ℕ} (ht : t ≤ n) (hu : t ≤ m) (s : ℕ) :
    min t (count x s) ≤ min t (count y s) + 1 ∧
    min t (count y s) ≤ min t (count x s) + 1 := by
  have := h.left s
  have := h.right s
  omega

theorem twine : ∀ (n m c : ℕ), Couple (Twine n m c) (tuples n) (tuples m)
| 0, 0, _ => .leaf ⟨rfl,rfl,by simp,by simp,by simp,by simp⟩
| 0, m+1, c => by
  rw [tuples, power, power]
  apply Couple.rightU
  filter_upwards [tailU c] with a ha
  apply (twine 0 m a).mapRight (b := List.cons a)
  intro x y h
  have hx := List.length_eq_zero_iff.mp h.len1
  subst x
  exact ⟨rfl,congrArg Nat.succ h.len2,by simp,above_cons ha h.above2,
    by simp,by simp [count]⟩
| n+1, m, c => by
  change Couple _ (U >>= fun a ↦ tuples n >>= fun x ↦ pure (a::x)) _
  apply Couple.leftU
  filter_upwards [tailU c] with a ha
  exact (twine m n a).swap.mapLeft (a := List.cons a) fun _ _ h ↦ h.add ha
termination_by n m _ => n+m

end Layers
