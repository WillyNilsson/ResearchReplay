import Cube.Central
import Cube.Frame

/-! Exposing two fresh coordinates of a coefficient vector costs a
factor of at most three quarters in row probability. -/

namespace Cube.Table

open Finset
open Rounding (toggle)
open scoped Classical

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] {W : Finset (C → ℝ)}
  {z : C → ℝ} {i j : C} {b : Row C}

def allowed (W : Finset (C → ℝ)) : Finset (Row C) :=
  univ.filter fun b => ∀ z ∈ W, passes z b

def core (W : Finset (C → ℝ)) := W.biUnion supp

@[simp] theorem mem_allowed : b ∈ allowed W ↔ ∀ z ∈ W, passes z b := by simp [allowed]

@[simp] theorem mem_allowed_insert :
    b ∈ allowed (insert z W) ↔ passes z b ∧ b ∈ allowed W := by simp

theorem jump_toggle (z : C → ℝ) (i : C) (b : Row C) :
    z ⬝ᵥ vector (toggle i b) = z ⬝ᵥ vector b - 2 * z i * vector b i := by
  have he : vector (toggle i b) = vector b - Pi.single i (2 * vector b i) := by
    funext j
    by_cases h : j = i
    · subst j
      cases hb : b i <;> norm_num [vector, toggle, hb]
    · simp [vector, toggle, h]
  rw [he, dotProduct_sub, dotProduct_single]
  ring

theorem value_ne_toggle (hi : i ∈ supp z) (b : Row C) :
    z ⬝ᵥ vector (toggle i b) ≠ z ⬝ᵥ vector b := by
  have nz : 2 * z i * vector b i ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) (mem_supp.mp hi)) ?_
    unfold vector
    split <;> norm_num
  rw [jump_toggle]
  intro he
  exact nz (by linarith)

theorem four_fail (hi : i ∈ supp z) (hj : j ∈ supp z) (hne : i ≠ j) (b : Row C) :
    ¬ (passes z b ∧ passes z (toggle i b) ∧ passes z (toggle j b) ∧
        passes z (toggle i (toggle j b))) := by
  rintro ⟨hb, hbi, hbj, hbij⟩
  have cancel (x : Row C) (k : C) (hk : k ∈ supp z) (hx : passes z x)
      (hy : passes z (toggle k x)) : z ⬝ᵥ vector (toggle k x) = -(z ⬝ᵥ vector x) := by
    have hh := value_ne_toggle hk x
    rcases hx with h | h <;> rcases hy with h' | h' <;> rw [h, h'] at hh ⊢ <;> norm_num at *
  have ha := cancel b i hi hb hbi
  have hc := cancel b j hj hb hbj
  have hd := cancel (toggle j b) i hi hbj hbij
  have he : vector (toggle j b) i = vector b i := by simp [vector, toggle, hne]
  rw [jump_toggle] at ha
  rw [jump_toggle, he] at hd
  rcases hb with h | h <;> linarith

theorem fresh_same (hi : i ∉ core W) (b : Row C) :
    toggle i b ∈ allowed W ↔ b ∈ allowed W := by
  have he (v : C → ℝ) (hv : v ∈ W) : passes v (toggle i b) ↔ passes v b := by
    have hi' : v i = 0 := by
      by_contra hn
      exact hi (mem_biUnion.mpr ⟨v, hv, mem_supp.mpr hn⟩)
    simp [passes, jump_toggle, hi']
  simp only [mem_allowed]
  exact ⟨fun h v hv => (he v hv).mp (h v hv), fun h v hv => (he v hv).mpr (h v hv)⟩

/-- Count a four-point orbit with multiplicity. -/
theorem fresh_count (hi : i ∈ supp z) (hj : j ∈ supp z) (hne : i ≠ j)
    (hi' : i ∉ core W) (hj' : j ∉ core W) :
    4 * (allowed (insert z W)).card ≤ 3 * (allowed W).card := by
  let I := toggle i
  let J := toggle j
  let F (b : Row C) := if b ∈ allowed (insert z W) then (1 : ℕ) else 0
  let G (b : Row C) := if b ∈ allowed W then (1 : ℕ) else 0
  have h (b : Row C) : F b + F (I b) + F (J b) + F (I (J b)) ≤ 3 * G b := by
    by_cases hb : b ∈ allowed W
    · have hno := four_fail hi hj hne b
      simp only [I, J, F, G, mem_allowed_insert, fresh_same hi', fresh_same hj',
        hb, and_true, if_true]
      split_ifs <;> first | decide | contradiction | exact (hno ⟨by assumption, by assumption,
        by assumption, by assumption⟩).elim
    · simp only [I, J, F, G, mem_allowed_insert, fresh_same hi', fresh_same hj', hb, and_false, if_false, mul_zero, add_zero, le_refl]
  have hs := sum_le_sum (s := univ) (fun b _ => h b)
  simp only [sum_add_distrib, I.sum_comp F, J.sum_comp F,
    ← mul_sum] at hs
  have he : ∑ b, F (I (J b)) = ∑ b, F b := (J.trans I).sum_comp F
  have hf : ∑ b, F b = (allowed (insert z W)).card := by
    simp only [F, sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id]
  have hg : ∑ b, G b = (allowed W).card := by
    simp only [G, sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id]
  rw [he, hf, hg] at hs
  omega

end
end Cube.Table
