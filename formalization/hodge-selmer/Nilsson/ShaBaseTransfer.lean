module

public import Nilsson.ShaBaseData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Counting the outputs. For each fixed twist the map on the original
curves is injective. Collisions between different twists are allowed. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase
open LinearMap Module Finset
open scoped Classical

variable {X Y U : Type*} [Finite X] [Finite Y] [Fintype U] [Nonempty U]

theorem aggregate (f : X → U → Y) (inj : ∀ u, Function.Injective fun x => f x u)
    (A : X → U → Prop) (Q : Y → Prop) (transfer : ∀ x u, A x u → Q (f x u))
    (p q : ℕ) (h : ∀ x, p * Fintype.card U ≤ q * Nat.card {u // A x u}) :
    p * Nat.card X ≤ q * Nat.card {y // Q y} := by
  let := Fintype.ofFinite X
  have he (u : U) : Nat.card {x // A x u} ≤ Nat.card {y // Q y} :=
    Nat.card_le_card_of_injective (fun z => ⟨f z.val u,transfer z.val u z.property⟩)
      (fun a b e => Subtype.ext (inj u (congrArg (fun z : {y // Q y} => z.val) e)))
  have hh : (∑ x : X, Nat.card {u // A x u}) = ∑ u, Nat.card {x // A x u} := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,card_filter]
    rw [sum_comm]
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := U))
  calc
    _ = ∑ _x : X, p * Fintype.card U := by
      rw [sum_const,card_univ,smul_eq_mul,Nat.card_eq_fintype_card]
      ring
    _ ≤ q * ∑ x : X, Nat.card {u // A x u} := by
      rw [mul_sum]
      exact sum_le_sum fun x _ => h x
    _ ≤ q * ∑ _u : U, Nat.card {y // Q y} := by
      rw [hh]
      exact Nat.mul_le_mul_left _ (sum_le_sum fun u _ => he u)
    _ = _ := by rw [sum_const,card_univ,smul_eq_mul]; ring

variable {P : Type*} [Fintype P]
  {V : X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module F (V x)] [∀ x, Finite (V x)]
  (B : ∀ x, (P → F) → Pairing (V x)) (bit : ∀ x, P → V x → V x → F)
  (law : ∀ x, BitLaw (B x) (bit x)) (sep : ∀ x, Separates (bit x))
  (alt : ∀ x u, Alt (B x u))
  (D : ∀ x u, Minimal (B x u) → Data (B x u))
  (f : X → (P → F) → Y) (inj : ∀ u, Function.Injective fun x => f x u)
  (Q : Y → Prop) (transfer : ∀ x u h, (D x u h).Outcome → Q (f x u))

include law sep alt inj transfer

/-- This uses the Kummer and duality data only for twists with
minimal radical. There is no common choice of coordinates across curves. -/
theorem twist_count :
    Nat.card X ≤ 3 * Nat.card {y // Q y} := by
  have hp (x : X) : 1 * Fintype.card (P → F) ≤ 3 * Nat.card {u // Minimal (B x u)} := by
    have hh := (balanced_iff (B x) (bit x) (law x)).mpr (sep x)
    rcases (show finrank F (V x) % 2 = 0 ∨ finrank F (V x) % 2 = 1 by omega) with hr|hr
    · have := even_proportion (B x) (alt x) hh hr
      omega
    have := odd_proportion (B x) (alt x) hh hr
    omega
  simpa only [one_mul] using aggregate f inj (fun x u => Minimal (B x u)) Q
    (fun x u h => transfer x u h ((D x u h).conclusion h)) 1 3 hp

theorem twist_count_odd (odd : ∀ x, finrank F (V x) % 2 = 1) :
    5 * Nat.card X ≤ 6 * Nat.card {y // Q y} := by
  refine aggregate f inj (fun x u => Minimal (B x u)) Q
    (fun x u h => transfer x u h ((D x u h).conclusion h)) 5 6 (fun x => ?_)
  exact (odd_proportion (B x) (alt x) ((balanced_iff (B x) (bit x) (law x)).mpr (sep x))
    (odd x)).le

end Nilsson.ShaBase
end
