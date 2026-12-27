import Scale.Search
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite sampling with replacement, by integer counting alone. -/
namespace Scale
open Finset

private theorem first_terms (n x y : ℕ) :
    (x+n*y)*x^n ≤ x*(x+y)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ ((x+n*y)*x^n)*(x+y) := by
        rw [pow_succ]
        nlinarith only [Nat.zero_le (n*y*y*x^n)]
      _ ≤ (x*(x+y)^n)*(x+y) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ,mul_assoc]

private theorem halve {n x y : ℕ} (hn : 0 < n) (h : x ≤ n*y) :
    2*x^n ≤ (x+y)^n := by
  by_cases hx : x=0
  · simp [hx,zero_pow hn.ne']
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hx)
  calc
    _ = (x+x)*x^n := by ring
    _ ≤ (x+n*y)*x^n := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := first_terms _ _ _

theorem hit_all {P A : Type} [Fintype P] [Fintype A] [Nonempty A]
    (good : P → Finset A) {r m : ℕ} (hr : 0 < r)
    (hp : Fintype.card P < 2^m) (ha : ∀ p, Fintype.card A ≤ r*(good p).card) :
    ∃ f : Fin (r*m) → A, ∀ p, ∃ i, f i ∈ good p := by
  classical
  let V := Fin (r*m) → A
  let miss (p : P) := univ \ good p
  let bad (p : P) : Finset V := Fintype.piFinset fun _ ↦ miss p
  have bound (p : P) : (bad p).card*2^m ≤ Fintype.card V := by
    have hg : (miss p).card+(good p).card=Fintype.card A := by
      have hh := card_le_univ (good p)
      unfold miss
      rw [card_sdiff_of_subset (subset_univ _), card_univ]
      omega
    have h := halve (x:=(miss p).card) (y:=(good p).card) hr
      (le_trans (card_le_univ _) (ha p))
    change (Fintype.piFinset (fun _ : Fin (r*m) ↦ miss p)).card * 2^m ≤
      Fintype.card (Fin (r*m) → A)
    rw [Fintype.card_piFinset_const,Fintype.card_pi_const,mul_comm,
      pow_mul,pow_mul,← mul_pow,← hg]
    exact Nat.pow_le_pow_left h _
  have small : (univ.biUnion bad).card < (univ : Finset V).card := by
    apply (Nat.mul_lt_mul_right (a:=2^m) (Nat.pow_pos (by decide))).mp
    calc
      _ ≤ (∑ p, (bad p).card)*2^m := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ p, (bad p).card * 2^m := Finset.sum_mul ..
      _ ≤ ∑ _p : P, Fintype.card V := sum_le_sum fun p _ ↦ bound p
      _ = Fintype.card P * Fintype.card V := by simp
      _ < 2^m * Fintype.card V :=
        (Nat.mul_lt_mul_right Fintype.card_pos).mpr hp
      _ = _ := by rw [card_univ,mul_comm]
  obtain ⟨f,_,hf⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨f,?_⟩
  intro p
  by_contra! h
  apply hf
  exact mem_biUnion.mpr ⟨p,mem_univ _, Fintype.mem_piFinset.mpr fun i ↦
    mem_sdiff.mpr ⟨mem_univ _,h i⟩⟩

end Scale
