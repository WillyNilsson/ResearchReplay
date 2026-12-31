module

public import Nilsson.BitRoot
public import Nilsson.BitLabels
public import Nilsson.SplitOrder
import Mathlib.Tactic.Ring

/-! Counting monic irreducible cubics before translation. -/

@[expose] public section
noncomputable section
namespace Nilsson.Bit
open Module Polynomial
open scoped Classical

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

abbrev Cubics (k : Type*) [Field k] :=
  {p : k[X] // p.Monic ∧ Irreducible p ∧ p.natDegree = 3}

variable [Finite E] (d : finrank k E = 3)

def forget (s : Labels k E) : k × Cubics k :=
  (s.1,⟨minpoly k s.2.val,minpoly.monic (IsIntegral.of_finite _ _),irreducible s,cubic d s⟩)

theorem forget_fiber (u : k × Cubics k) :
    Nonempty ({s // forget d s = u} ≃ Gal(E/k)) := by
  obtain ⟨s,ht,hp⟩ := label_exists d u.1 u.2.val u.2.property.1 u.2.property.2.1 u.2.property.2.2
  have he (σ : Gal(E/k)) : forget d (shift s σ) = u := by
    refine Prod.ext ht (Subtype.ext ?_)
    change minpoly k (σ s.2.val) = u.2.val
    rw [minpoly.algEquiv_eq,hp]
  let f : Gal(E/k) → {s // forget d s = u} := fun σ => ⟨shift s σ,he σ⟩
  have hi : Function.Injective f :=
    fun _ _ h => shift_injective d s (congrArg Subtype.val h)
  have hs : Function.Surjective f := by
    rintro ⟨r,hr⟩
    have h₁ : r.1 = u.1 := congrArg Prod.fst hr
    have h₂ : minpoly k r.2.val = u.2.val := congrArg (fun z => z.2.val) hr
    obtain ⟨σ,hσ⟩ := shift_exhaust d s r (by rw [poly,poly,ht,hp,h₁,h₂])
    exact ⟨σ,Subtype.ext hσ⟩
  exact ⟨(Equiv.ofBijective f ⟨hi,hs⟩).symm⟩

include d in
theorem cubic_count_of_extension : 3 * Nat.card (Cubics k) = Nat.card k ^ 3 - Nat.card k := by
  have := Finite.of_injective _ (algebraMap k E).injective
  have h := Split.fiber_card (forget d) (forget_fiber d)
  rw [labels_count d,Nat.card_prod,IsGalois.card_aut_eq_finrank,d] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := k))
  rw [h]
  ring

theorem cubic_count (k : Type*) [Field k] [Finite k] :
    3 * Nat.card (Cubics k) = Nat.card k ^ 3 - Nat.card k := by
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  exact cubic_count_of_extension (FiniteField.finrank_extension k (ringChar k) 3)

end Nilsson.Bit
end
