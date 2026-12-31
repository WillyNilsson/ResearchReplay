module

public import Nilsson.GoldGeometry
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Choosing the tower parameters before the height limit

For any fixed positive lower mass, upper mass, moment bound and inverse
frequency r, choose a color threshold n and hence k = 4rn. The resulting
positive mass bound is uniform over every comparison meeting the error
bounds, including those on arbitrarily large windows.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Goldfeld

/-- An admissible choice of n. The tolerance on the projection is a quarter
of the pre-designation mass lower bound divided by the inverse frequency. -/
structure Cutoff (r n : ℕ) (τ M B : ℝ) : Prop where
  ratio : 0 < r
  mass : 0 < τ
  upper : 0 ≤ M
  moment : 0 < B
  many : 16*r ≤ n
  edge : (1/2 : ℝ)^n ≤ (τ/(4*r))^2 / (8*B*(M + τ/(4*r)))

theorem exists_cutoff {r : ℕ} {τ M B : ℝ} (hr : 0 < r)
    (ht : 0 < τ) (hm : 0 ≤ M) (hb : 0 < B) :
    ∃ N : ℕ, ∀ n ≥ N, Cutoff r n τ M B := by
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one
    (show 0 < (τ/(4*r))^2 / (8*B*(M + τ/(4*r))) by positivity)
    (show (1/2 : ℝ) < 1 by norm_num)
  refine ⟨max N (16*r), fun n hn => ⟨hr,ht,hm,hb,(max_le_iff.mp hn).2,?_⟩⟩
  exact (pow_le_pow_of_le_one (by positivity) (by norm_num) (max_le_iff.mp hn).1).trans hN.le

namespace Cutoff
variable {r n : ℕ} {τ M B : ℝ} (h : Cutoff r n τ M B)

include h in
theorem frequent {I : Type*} [DecidableEq I] {s z : Finset I} {f : I → Bit}
    (hz : z ⊆ s) (hc : ∀ b, s.card ≤ r * Sample.count f b z)
    (hs : 2*r ≤ s.card) (hm : 2*(4*r*n) < z.card) :
    Sample.Frequent s z f r (4*r*n) n := by
  have hn := h.many
  have hr := h.ratio
  have hn' : 0 < n := by omega
  have hk : 2 ≤ 4*r*n := by
    exact (show 2 ≤ 4*r by omega).trans (Nat.le_mul_of_pos_right _ hn')
  have hd : s.card ≤ r*z.card := (hc 0).trans (Nat.mul_le_mul_left _
    (Finset.card_filter_le _ _))
  refine ⟨hz,hc,hd,hs,hm,le_rfl,?_,hk,hn'⟩
  have hbit : Fintype.card Bit = 2 := ZMod.card _
  rw [hbit]
  calc
    _ = 16*r*n := by ring
    _ ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hn

variable {K : Type*} [Field K] [CharZero K] {O : Subring K} {ρ : O →+* ZMod 2}
  {Γ G : Type*} [Mul Γ] [Fintype G] {hρ : Residue ρ}
  {A Ω I : Type*} {U D : Ω → Type*} [Fintype A] [Fintype Ω] [DecidableEq I]
  [∀ o, Fintype (U o)] [∀ o, Fintype (D o)]
  {T : Sample.Pool A I Bit r (4*r*n) n} {W : Window I U}
  {P : ∀ o, Finset I → Draw I (U o) (D o)} {R : Ω → Reference O Γ G}
  (C : Comparison T W P R hρ)

include h in
theorem saving_lower (hl : τ ≤ T.total) (hu : T.total ≤ M) (hb : C.B ≤ B)
    (hd : C.δ ≤ τ/(4*r)) (he : C.e ≤ (τ/(4*r))^2 / (8*B*(M + τ/(4*r)))) :
    (τ/(4*r))^2 / (2*B) ≤ C.saving := by
  let c := τ/(4*r)
  have ht := h.mass
  have hr := h.ratio
  have hm := h.upper
  have hb' := h.moment
  have hc : 0 < c := by unfold c; positivity
  have hfirst : c ≤ T.total/(2*r) - C.δ := by
    have hrw : τ/(2*r) = c+c := by unfold c; field_simp; ring
    have hx := div_le_div_of_nonneg_right hl (show 0 ≤ 2*(r : ℝ) by positivity)
    rw [hrw] at hx
    change C.δ ≤ c at hd
    linarith only [hx, hd]
  have hpos : c^2/B ≤ (T.total/(2*r) - C.δ)^2/C.B := by
    exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ hc.le hfirst 2) C.pos hb
  have hloss : 2*((1/2 : ℝ)^n + C.e) * (T.total + C.δ) ≤ c^2/(2*B) := by
    let E := c^2/(8*B*(M+c))
    have h₁ : 2*((1/2 : ℝ)^n + C.e) ≤ 2*(E+E) :=
      mul_le_mul_of_nonneg_left (add_le_add h.edge he) (by norm_num)
    calc
      _ ≤ 2*((1/2 : ℝ)^n + C.e) * (M+c) :=
        mul_le_mul_of_nonneg_left (add_le_add hu hd) (by have := C.err; positivity)
      _ ≤ 2*(E+E)*(M+c) := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = c^2/(2*B) := by unfold E; field_simp; ring
  change c^2/(2*B) ≤ _
  unfold Comparison.saving
  have hrw : c^2/B = c^2/(2*B) + c^2/(2*B) := by field_simp; ring
  linarith only [hpos, hloss, hrw]

include h in
/-- Uniform strictly positive lower bound, after removing all weights. -/
theorem positive_mass [∀ o, Finite (R o).space]
    (hl : τ ≤ T.total) (hu : T.total ≤ M) (hb : C.B ≤ B)
    (hd : C.δ ≤ τ/(4*r)) (he : C.e ≤ (τ/(4*r))^2 / (8*B*(M + τ/(4*r)))) :
    0 < ((τ/(4*r))^2 / (2*B)) / ((2*r : ℕ) : ℝ)^(4*r*n) ∧
    ((τ/(4*r))^2 / (2*B)) / ((2*r : ℕ) : ℝ)^(4*r*n) ≤
      W.raw (4*r*n) (Window.twoDraws P) := by
  have ht := h.mass
  have hr := h.ratio
  have hb' := h.moment
  exact ⟨by positivity, (div_le_div_of_nonneg_right
    (h.saving_lower C hl hu hb hd he) (by positivity)).trans C.mass_lower⟩

end Cutoff
end Nilsson.Goldfeld
end

