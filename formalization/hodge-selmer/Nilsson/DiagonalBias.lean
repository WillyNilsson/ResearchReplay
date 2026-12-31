module

public import Nilsson.DiagonalCube
public import Nilsson.DiagonalRank

/-!
The special tensors coming from binary phase differences have a
dimension-free diagonal rank bound by induction on their order.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Digits

open Module Finset
open scoped Classical fwdDiff BigOperators

variable {E : Type} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] {k : ℕ}

omit [Module (ZMod 2) E] in
theorem many_large (f : E → ℝ) (hf : ∀ x, f x ≤ 1) {δ : ℝ} (hm : δ ≤ 𝔼 x, f x)
    {t : ℕ} (ht : 2 ≤ δ * t) : Fintype.card E ≤ t * Fintype.card {x // δ/2 ≤ f x} := by
  have he (x : E) : f x ≤ (if δ/2 ≤ f x then (1:ℝ) else 0) + δ/2 := by
    split
    · have hδ : 0 ≤ δ := by
        by_contra! h
        linarith [mul_nonpos_of_nonpos_of_nonneg h.le (Nat.cast_nonneg (α:=ℝ) t)]
      linarith [hf x]
    · linarith
  have h := hm.trans (expect_le_expect (s := Finset.univ) (fun x _ => he x))
  rw [expect_add_distrib,Fintype.expect_const,Fintype.expect_eq_sum_div_card,sum_boole] at h
  have hp : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  have h₁ : δ/2 * Fintype.card E ≤ (univ.filter (fun x => δ/2 ≤ f x)).card :=
    (le_div_iff₀ hp).mp (by linarith)
  have hc : (Fintype.card E : ℝ) ≤ t * ((univ.filter (fun x => δ/2 ≤ f x)).card : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right ht hp.le,
      mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) t)]
  rw [Fintype.card_subtype]
  exact_mod_cast hc

theorem sign_le (T : BinaryTensor E k) : signAvg T ≤ 1 := by
  have he : (𝔼 _ : E, 𝔼 _ : Fin (k+1) → E, (1:ℝ)) = 1 := by
    simp only [Fintype.expect_const]
  refine le_trans ?_ he.le
  exact expect_le_expect fun y _ => expect_le_expect fun x _ => by split <;> norm_num

theorem sign_front (T : BinaryTensor E (k+1)) :
    signAvg T = 𝔼 x, signAvg (front T x) := by
  unfold signAvg
  conv_rhs => rw [expect_comm]
  simp_rw [expect_cons (n := k+1),front_apply]
  rfl

theorem sign_row (g : BinaryDual E) :
    (𝔼 y, if g y = 0 then (1:ℝ) else -1) = if g = 0 then 1 else 0 := by
  split
  · next h => simp [h]
  next hg =>
    obtain ⟨z,hz⟩ : ∃ z, g z ≠ 0 := by
      by_contra! h
      exact hg (LinearMap.ext h)
    let f : E → ℝ := fun y => if g y = 0 then 1 else -1
    have h : (𝔼 y, f y) = -(𝔼 y, f y) := by
      rw [← expect_neg_distrib]
      apply Fintype.expect_equiv (Equiv.addRight z)
      intro y
      have hb : ∀ a b : ZMod 2, b ≠ 0 → (a+b = 0 ↔ a ≠ 0) := by decide
      simp only [f,Equiv.coe_addRight,map_add,hb _ _ hz]
      split <;> simp_all
    change (𝔼 y, f y) = 0
    linarith

theorem sign_base (T : BinaryTensor E 0) (A : E →ₗ[ZMod 2] BinaryDual E)
    (diag : ∀ x, T (fun _ => x) = A x) :
    signAvg T = ((2:ℝ)^Rank₂ A)⁻¹ := by
  unfold signAvg
  rw [expect_comm,expect_cons,← kernel_density A]
  have hv (x : E) (v : Fin 0 → E) :
      (Fin.cons x v : Fin 1 → E) = fun _ => x := by
    funext i
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero]
    | succ i => exact Fin.elim0 i
  simp_rw [hv,diag,sign_row,Fintype.expect_const]

def rankLimit : ℕ → ℝ → ℕ
  | 0,δ => ⌈1/δ⌉₊
  | k+1,δ => growBound ⌈2/δ⌉₊ (rankLimit k (δ/2))

theorem diagonal_limit (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ (E : Type) [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
      (T : BinaryTensor E k) (A : E →ₗ[ZMod 2] BinaryDual E), IsCube T →
      (∀ x, T (fun _ => x) = A x) → δ ≤ signAvg T → Rank₂ A ≤ rankLimit k δ := by
  induction k generalizing δ with
  | zero =>
    let R := ⌈1/δ⌉₊
    have hR : 1/δ ≤ (R : ℝ) := Nat.le_ceil _
    intro E _ _ _ T A _ diag hs
    rw [sign_base T A diag,← one_div] at hs
    have hu : (2:ℝ)^Rank₂ A ≤ 1/δ := by
      rw [le_div_iff₀ hδ,mul_comm]
      exact (le_div_iff₀ (by positivity)).mp hs
    have h : 2^Rank₂ A ≤ R := by exact_mod_cast hu.trans hR
    exact Nat.lt_two_pow_self.le.trans h
  | succ k ih =>
    let t := ⌈2/δ⌉₊
    let r := rankLimit k (δ/2)
    have ht : 2/δ ≤ (t : ℝ) := Nat.le_ceil _
    have hr := ih (δ/2) (by positivity)
    intro E _ _ _ T A cube diag hs
    rw [sign_front] at hs
    have hδt : 2 ≤ δ * t := by rw [mul_comm]; exact (div_le_iff₀ hδ).mp ht
    have hd := many_large (fun x => signAvg (front T x)) (fun _ => sign_le _) hs hδt
    have _ : Finite (BinaryDual E) := Finite.of_injective
      (fun f : BinaryDual E => (f : E → ZMod 2)) DFunLike.coe_injective
    let _ : Fintype (BinaryDual E) := Fintype.ofFinite _
    apply diagonal_rank (rows cube) A (rows_symm cube)
      {x | δ/2 ≤ signAvg (front T x)} hd (r := r)
    · intro x hx
      exact hr E (front T x) _ (cube.front x) (rows_slice cube x) hx
    exact fun x => (rows_diagonal cube x).trans (diag x)

def rankCut (L : ℕ) (ε : ℝ) :=
  (range (L+1)).sup (fun k => rankLimit k (ε^(2^(k+2))))


end Nilsson.Digits
