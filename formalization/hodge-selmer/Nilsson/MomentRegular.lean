module

public import Nilsson.MomentDyadic
public import Nilsson.MomentReduction
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# From geometric comparisons to the regular pair estimate

The input has a compact orbit budget coming from Lemma geo and a
finite dyadic majorant for the high cusp. Its boxes satisfy the
entrywise bounds and congruences, with no bound assumed on their
cardinalities.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Moment
open Finset
open scoped Classical

variable {Ω : Type*} [Finite Ω]

/-- At each occupied regular bin, translate labels inject into two pools.
The compact pool is bounded by the geometric sieve. The high-cusp pool
is bounded by the integrated lattice-point majorant. -/
def RegularOrbits (X C A η : ℝ) (j n : Ω → ℕ) : Prop :=
  ∀ a b, (∃ x, j x = a ∧ n x = b) → Regular X η (2^a) b →
    ∃ (T : Shells (C*X) (X^(1000*η)) (q b)) (k l : ℕ),
      (k : ℝ) ≤ A * compactTerm X η (q b) ∧ (l : ℝ) ≤ A * T.mass ∧
      Nonempty ((↥(bin j n a b) × Fin ((2^a)^2)) ↪ Fin (k+l))

def regularConstant (C A η : ℝ) :=
  A * ((1 + 4 * cuspConstant η * C^(10+η)) * 6^6)

theorem regularConstant_nonneg {C A η : ℝ} (hc : 1 ≤ C) (hA : 0 ≤ A) (hη : 0 < η) :
    0 ≤ regularConstant C A η := by
  have hh : 0 < C := zero_lt_one.trans_le hc
  have hk := cuspConstant_pos hη
  unfold regularConstant
  positivity

variable {X C A η : ℝ} {j n : Ω → ℕ}

theorem RegularOrbits.bin_bound (h : RegularOrbits X C A η j n)
    (hx : 1 ≤ X) (hc : 1 ≤ C) (hη : 0 < η) (hC : 6*C < X^η) (hA : 0 ≤ A)
    {a b : ℕ} (hocc : ∃ x, j x = a ∧ n x = b)
    (hr : Regular X η (2^a) b) (hb : 0 < b) (hu : (b : ℝ) ≤ C*X) :
    ((bin j n a b).card : ℝ) ≤ decay a * (regularConstant C A η * X^(4-η)) := by
  obtain ⟨T,k,l,hk,hl,⟨e⟩⟩ := h a b hocc hr
  have he := Fintype.card_le_of_injective e e.injective
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at he
  have h₁ := hk.trans (mul_le_mul_of_nonneg_left (hr.compact hx hη) hA)
  have h₂ := hl.trans (mul_le_mul_of_nonneg_left (hr.shells hx hc hη hC hb hu T) hA)
  have h₃ : ((bin j n a b).card : ℝ) * (2^a)^2 ≤ k + (l : ℝ) := by exact_mod_cast he
  have h₄ : (2 : ℝ)^a ≤ (2^a)^2 := by
    rw [sq]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  rw [decay, one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left h₄ (by positivity)).trans (h₃.trans ?_)
  unfold regularConstant
  linarith only [h₁,h₂]

private theorem regular_fiber (h : RegularOrbits X C A η j n)
    (hx : 1 ≤ X) (hc : 1 ≤ C) (hη : 0 < η) (hC : 6*C < X^η) (hA : 0 ≤ A)
    (hn : ∀ x, 0 < n x ∧ (n x : ℝ) ≤ C*X)
    (P : Finset Ω) (hr : ∀ x ∈ P, Regular X η (2^j x) (n x)) (a : ℕ) :
    ((P.filter (fun x => j x = a)).card : ℝ) ≤
      decay a * (C*X * (regularConstant C A η * X^(4-η))) := by
  let S := P.filter (fun x => j x = a)
  let N := S.image n
  have hX : 0 < X := zero_lt_one.trans_le hx
  have hpos : 0 < C := zero_lt_one.trans_le hc
  have hn' : (N.card : ℝ) ≤ C*X := by
    have hs : N ⊆ Icc 1 ⌊C*X⌋₊ := by
      intro b hb
      obtain ⟨x,_,rfl⟩ := mem_image.mp hb
      exact mem_Icc.mpr ⟨(hn x).1,Nat.le_floor (hn x).2⟩
    have hf := card_le_card hs
    rw [Nat.card_Icc] at hf
    exact le_trans (Nat.cast_le.mpr (by omega)) (Nat.floor_le (by positivity))
  change (S.card : ℝ) ≤ _
  rw [card_eq_sum_card_fiberwise (s := S) (t := N) (f := n) (fun _ => mem_image_of_mem _),
    Nat.cast_sum]
  calc
    _ ≤ ∑ _b ∈ N, decay a * (regularConstant C A η * X^(4-η)) := by
      apply sum_le_sum
      intro b hb
      have hsub : S.filter (fun x => n x = b) ⊆ bin j n a b := by
        intro x hx'
        obtain ⟨hs,hnx⟩ := mem_filter.mp hx'
        rw [bin, Set.Finite.mem_toFinset]
        exact ⟨(mem_filter.mp hs).2,hnx⟩
      refine le_trans (Nat.cast_le.mpr (card_le_card hsub)) ?_
      obtain ⟨x,hx',rfl⟩ := mem_image.mp hb
      obtain ⟨hp,rfl⟩ := mem_filter.mp hx'
      exact h.bin_bound hx hc hη hC hA ⟨x,rfl,rfl⟩ (hr x hp) (hn x).1 (hn x).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_left_comm (decay a) (C*X)]
      have hh := regularConstant_nonneg hc hA hη
      have hd := decay_nonneg a
      exact mul_le_mul_of_nonneg_right hn' (by positivity)


/-- The complete regular estimate for the specified comparison hypotheses. -/
theorem RegularOrbits.bound (h : RegularOrbits X C A η j n)
    (hx : 1 ≤ X) (hc : 1 ≤ C) (hη : 0 < η) (hC : 6*C < X^η) (hA : 0 ≤ A)
    (hn : ∀ x, 0 < n x ∧ (n x : ℝ) ≤ C*X) :
    (regularCount X η j n : ℝ) ≤ 2*C*regularConstant C A η * X^(5-η) := by
  let := Fintype.ofFinite Ω
  let P := univ.filter (fun x => Regular X η (2^j x) (n x))
  have hr (x : Ω) (hx : x ∈ P) : Regular X η (2^j x) (n x) := (mem_filter.mp hx).2
  have hX : 0 < X := zero_lt_one.trans_le hx
  have hpos : 0 < C := zero_lt_one.trans_le hc
  have hh := regularConstant_nonneg hc hA hη
  rw [regularCount,Nat.card_eq_fintype_card, Fintype.card_subtype]
  change (P.card : ℝ) ≤ _
  rw [card_eq_sum_card_fiberwise (s := P) (t := P.image j) (f := j) (fun _ => mem_image_of_mem _),
    Nat.cast_sum]
  have H := decay_bound (by positivity : 0 ≤ C*X * (regularConstant C A η * X^(4-η)))
    (P.image j) (fun i _ => regular_fiber h hx hc hη hC hA hn P hr i)
  refine H.trans (le_of_eq ?_)
  rw [show 5-η = 1+(4-η) by ring,Real.rpow_add hX,Real.rpow_one]
  ring

end Nilsson.Moment
end
