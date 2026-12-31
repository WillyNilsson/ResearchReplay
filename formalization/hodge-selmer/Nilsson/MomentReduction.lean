module

public import Nilsson.MomentPairs
public import Nilsson.MomentSaving
public import Nilsson.MomentModulus
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reduction of the large-group second-moment tail to the regular range

The only counting hypotheses concern exceptional bins and their
translate-orbit encodings. The remaining count is over pairs meeting
explicit regularity, size, squarefreeness and prime capture conditions.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Moment
open Finset
open scoped Classical

variable {Ω : Type*} [Finite Ω]

def bin (j n : Ω → ℕ) (a b : ℕ) :=
  (Set.toFinite {x | j x = a ∧ n x = b}).toFinset

/-- Inject translates into bounded orbit sets only at occupied exceptional bins. -/
def ExceptionalOrbits (X B η : ℝ) (j n : Ω → ℕ) : Prop :=
  ∀ a b, (∃ x, j x = a ∧ n x = b) → Exceptional X (X^η) (2^a) b →
    OrbitWitness (bin j n a b) X B η a b

def regularCount (X η : ℝ) (j n : Ω → ℕ) :=
  Nat.card {x : Ω // Regular X η (2^j x) (n x)}

theorem regular_reduction {X C B η : ℝ} (hX : 1 ≤ X) (hC : 1 ≤ C) (hB : 0 ≤ B)
    (hη : 0 < η) (j n : Ω → ℕ)
    (hn : ∀ x, 0 < n x ∧ (n x : ℝ) ≤ C*X) (hW : ExceptionalOrbits X B η j n) :
    (Nat.card Ω : ℝ) ≤ B * (savingConstant C η * X^(5-η/20)) + regularCount X η j n := by
  let := Fintype.ofFinite Ω
  let p (x : Ω) := Exceptional X (X^η) (2^j x) (n x)
  let P := univ.filter p
  have hp (x : Ω) : x ∈ P ↔ p x := by simp [P]
  have h₁ : (P.card : ℝ) ≤ B * (savingConstant C η * X^(5-η/20)) := by
    refine orbit_saving hX hC hB hη P j n ?_ ?_
    · exact fun x hx => ⟨(hn x).1,(hn x).2,(hp x).mp hx⟩
    intro a b hab
    obtain ⟨x,hx,rfl,rfl⟩ := hab
    have H := hW _ _ ⟨x,rfl,rfl⟩ ((hp x).mp hx)
    have he : P.filter (fun y => j y = j x ∧ n y = n x) = bin j n (j x) (n x) := by
      ext y
      simp only [mem_filter, hp, bin, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        and_iff_right_iff_imp]
      rintro ⟨he,hf⟩
      unfold p
      rw [he,hf]
      exact (hp x).mp hx
    rw [he]
    exact H
  have h₂ : (univ.filter (fun x => ¬ p x)).card ≤ regularCount X η j n := by
    let f : ↥(univ.filter (fun x => ¬ p x)) → {x : Ω // Regular X η (2^j x) (n x)} :=
      fun x => ⟨x.val, regular_of_not_exceptional (by linarith) (hn x.val).1
        (mem_filter.mp x.property).2⟩
    have hinj : Function.Injective f := by
      intro x y he
      apply Subtype.ext
      change (f x).val = (f y).val
      rw [he]
    have hc := Nat.card_le_card_of_injective f hinj
    rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hc
    exact hc
  have he : P.card + (univ.filter (fun x => ¬ p x)).card = Nat.card Ω := by
    rw [Nat.card_eq_fintype_card, ← card_univ]
    exact card_filter_add_card_filter_not ..
  rw [← he, Nat.cast_add]
  exact add_le_add h₁ (by exact_mod_cast h₂)

variable {E : Type*} [Fintype E] {K L : E → Type*}
  [∀ e, AddCommGroup (K e)] [∀ e, AddCommGroup (L e)]
  [∀ e, Module (ZMod 2) (K e)] [∀ e, Module (ZMod 2) (L e)]
  [∀ e, Finite (K e)] [∀ e, Finite (L e)]


variable {V : E → Type*} [∀ e, AddCommGroup (V e)] [∀ e, Module (ZMod 2) (V e)]

/-- A single prime, hence a single localization map φ e, is chosen for
each e. The eligible x classes A e in the ambient space V e need not
belong to the ordinary Selmer subgroup ι e (K e). -/
abbrev Samples (φ : ∀ e, K e →ₗ[ZMod 2] L e) (ι : ∀ e, K e →ₗ[ZMod 2] V e)
    (A : ∀ e, Finset (V e)) := Σ e, StrongPair (φ e) (ι e) (A e)

/-- Large-group part of Proposition tail reduced to bounding the regular pairs.
This finite inequality uses the availability of k/2 strong classes (Lemma change)
and the orbit estimate at exceptional bins. The smaller Selmer groups need
the separate arithmetic count in the paper. -/
theorem second_moment_reduction {X C B η : ℝ} (hX : 1 ≤ X) (hC : 1 ≤ C)
    (hB : 0 ≤ B) (hη : 0 < η) (φ : ∀ e, K e →ₗ[ZMod 2] L e)
    (ι : ∀ e, K e →ₗ[ZMod 2] V e) (hi : ∀ e, Function.Injective (ι e))
    (A : ∀ e, Finset (V e)) (hA : ∀ e, Nat.card (K e) ≤ 2 * (A e).card)
    (hK : ∀ e, 8 ≤ Nat.card (K e)) (hL : ∀ e, Nat.card (L e) ≤ 4)
    (j n : Samples φ ι A → ℕ) (hn : ∀ x, 0 < n x ∧ (n x : ℝ) ≤ C*X)
    (hW : ExceptionalOrbits X B η j n) :
    (∑ e, (Nat.card (K e) : ℝ)^2) ≤
      32 * (B * (savingConstant C η * X^(5-η/20)) + regularCount X η j n) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (regular_reduction hX hC hB hη j n hn hW) (by norm_num))
  rw [Nat.card_sigma, Nat.cast_sum, mul_sum]
  apply sum_le_sum
  intro e _
  exact_mod_cast many_strong_pairs (φ e) (ι e) (hi e) (A e) (hA e) (hK e) (hL e)

end Nilsson.Moment
end
