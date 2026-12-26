import Borel.Cube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A denominator obstruction to short words

Each permitted step has two integral linear coefficients per row and an
integral constant after multiplication by five. This larger class contains
the coordinate-plane rotations with cosine 3/5 and sine ±4/5, the unit
translations and the identity. No orthogonality assumption is needed.
-/

namespace WordLower

open Metric

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d n L : ℕ}

noncomputable def centre (d : ℕ) (t : ℝ) : Space d := WithLp.toLp 2 (fun _ => t)

def Letter (f : Space d → Space d) : Prop :=
  ∀ i : Fin d, ∃ (j k : Fin d) (a b c : ℤ),
    ∀ x : Space d, 5 * f x i = a * x j + b * x k + c

/-- Identity letters are allowed, hence a word can be padded to any
larger bound. -/
inductive Word (d : ℕ) : ℕ → (Space d → Space d) → Prop where
  | start : Word d 0 id
  | step {n : ℕ} {f g : Space d → Space d} (w : Word d n f) (hg : Letter g) :
      Word d (n+1) (g ∘ f)

theorem identity : Letter (id : Space d → Space d) := by
  intro i
  exact ⟨i, i, 5, 0, 0, fun x => by simp⟩

theorem translate (v : Fin d → ℤ) :
    Letter (fun x : Space d => x + BorelRepair.intVec v) := by
  intro i
  refine ⟨i, i, 5, 0, 5 * v i, fun x => ?_⟩
  change 5 * (x i + (v i : ℝ)) = _
  push_cast
  ring

theorem denominator {g : Space d → Space d} (h : Word d n g) :
    ∀ i : Fin d, ∃ z : ℤ, (5 : ℝ) ^ (n + 1) * g (centre d (1/5)) i = z := by
  induction h with
  | start =>
    intro i
    exact ⟨1, by change (5 : ℝ) ^ (0 + 1) * (1/5) = (↑(1 : ℤ) : ℝ); norm_num⟩
  | @step n f g _ hg ih =>
    intro i
    obtain ⟨j, k, a, b, c, he⟩ := hg i
    obtain ⟨z, hz⟩ := ih j
    obtain ⟨w, hw⟩ := ih k
    refine ⟨a*z + b*w + c*5^(n+1), ?_⟩
    rw [Function.comp_apply, pow_succ (5:ℝ) (n+1), mul_assoc, he]
    push_cast
    rw [← hz, ← hw]
    ring

private theorem odd_pow (n : ℕ) : (5:ℤ)^n % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

private theorem gap {x : ℝ} (z : ℤ) (hx : (5:ℝ)^n * x = z) :
    1 / (2 * (5:ℝ)^n) ≤ dist x (1/2) := by
  have ho := odd_pow n
  have hz : (1:ℤ) ≤ |2*z - 5^n| := by
    rcases le_or_gt 0 (2*z - 5^n) with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_neg h]; omega
  have hr : (1:ℝ) ≤ |2*(z:ℝ) - 5^n| := by exact_mod_cast hz
  rw [Real.dist_eq, div_le_iff₀ (by positivity)]
  have he : |x - 1/2| * (2 * 5^n) = |2*(z:ℝ) - 5^n| := by
    rw [← hx, ← abs_of_pos (show (0:ℝ) < 2 * 5^n by positivity), ← abs_mul]
    congr 1
    ring
  exact he.symm ▸ hr

theorem distance {g : Space d → Space d} (h : Word d n g) :
    Real.sqrt d / (2 * (5:ℝ)^(n+1)) ≤
      dist (g (centre d (1/5))) (centre d (1/2)) := by
  let c := 1 / (2 * (5:ℝ)^(n+1))
  have hc : 0 ≤ c := by unfold c; positivity
  have eq : Real.sqrt d / (2 * (5:ℝ)^(n+1)) = Real.sqrt (∑ _ : Fin d, c^2) := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hc]
    simp [c, div_eq_mul_inv]
  rw [eq, EuclideanSpace.dist_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨z, hz⟩ := denominator h i
  exact (sq_le_sq₀ hc dist_nonneg).mpr (gap z hz)

theorem word_bound {g : Space d → Space d} {r : ℝ} (h : Word d L g)
    (hin : g (centre d (1/5)) ∈ ball (centre d (1/2)) r) :
    Real.sqrt d / (2 * (5:ℝ)^(L+1)) < r :=
  lt_of_le_of_lt (distance h) (mem_ball.mp hin)

end WordLower

namespace WordLower

open Metric

variable {d L : ℕ}

/-- The two signs of the coordinate rotation are obtained by taking b = ±4. -/
theorem rotation {f : Space d → Space d} (j k : Fin d) (b : ℤ)
    (hj : ∀ x, f x j = (3*x j - b*x k)/5)
    (hk : ∀ x, f x k = (3*x k + b*x j)/5)
    (hu : ∀ i, i ≠ j → i ≠ k → ∀ x, f x i = x i) : Letter f := by
  intro i
  by_cases ij : i = j
  · subst i
    refine ⟨j, k, 3, -b, 0, fun x => ?_⟩
    rw [hj]
    push_cast
    ring
  by_cases ik : i = k
  · subst i
    refine ⟨k, j, 3, b, 0, fun x => ?_⟩
    rw [hk]
    push_cast
    ring
  exact ⟨i, i, 5, 0, 0, fun x => by simp [hu i ij ik]⟩

theorem pad {n : ℕ} {g : Space d → Space d} (h : Word d n g) (hle : n ≤ L) :
    Word d L g := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Word.step (f := g) (g := id) ih identity

/-- Only the source cover and the target inclusion are needed. Consequently
the bound applies to arbitrary exact partitions, even without measurability. -/
theorem partition_lower {I : Type*} (s : I → Set (Space d)) (u : I → Space d → Space d)
    {r : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hw : ∀ i, ∃ n ≤ L, Word d n (u i))
    (hcover : ∀ x ∈ ball (centre d (1/5)) r, ∃ i, x ∈ s i)
    (ht : ∀ i, Set.MapsTo (u i) (s i) (ball (centre d (1/2)) r)) :
    Real.log (Real.sqrt d / (2 * r)) / Real.log 5 - 1 < (L : ℝ) := by
  obtain ⟨i, hi⟩ := hcover _ (mem_ball_self hr)
  obtain ⟨n, hn, hh⟩ := hw i
  have h := word_bound (pad hh hn) (ht i hi)
  have he : Real.sqrt d / (2 * r) < (5:ℝ)^(L+1) := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at h
    linarith
  have hl := Real.log_lt_log (by positivity) he
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hl
  rw [sub_lt_iff_lt_add, div_lt_iff₀ (Real.log_pos (by norm_num))]
  exact hl

end WordLower
