import Borel.WordDigits
import Borel.WordLower
import Mathlib.Tactic.FieldSimp

/-!
# Short translation words from Gaussian digits

Use only signed unit translations and the two coordinate-plane rotations
with cosine 3/5 and sine ±4/5. A word of cost n means a product of *at most*
n letters. The rotation and translation formulas are in the ambient
d-dimensional Euclidean space.
-/

open Function WordDigits

noncomputable section

namespace WordUpper

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d n m : ℕ} {i j : Fin d}

def shift (i : Fin d) (a : ℝ) (x : Space d) : Space d :=
  WithLp.toLp 2 fun l => x l + if l = i then a else 0

def pair (i j : Fin d) (a b : ℝ) (x : Space d) := shift i a (shift j b x)

def turn (i j : Fin d) (s : ℝ) (x : Space d) : Space d :=
  WithLp.toLp 2 fun l =>
    if l = i then (3 * x i - s * 4 * x j) / 5
    else if l = j then (s * 4 * x i + 3 * x j) / 5
    else x l

/-- Cost is an upper bound on the number of generator letters. -/
inductive Cost (d : ℕ) : ℕ → (Space d → Space d) → Prop where
  | empty : Cost d 0 id
  | unit (i : Fin d) (a : ℝ) (ha : a = 1 ∨ a = -1) : Cost d 1 (shift i a)
  | rotation {i j : Fin d} (h : i ≠ j) (s : ℝ) (hs : s = 1 ∨ s = -1) :
      Cost d 1 (turn i j s)
  | comp {n m : ℕ} {f g : Space d → Space d} (hf : Cost d n f) (hg : Cost d m g) :
      Cost d (n + m) (f ∘ g)
  | mono {n m : ℕ} {f : Space d → Space d} (hf : Cost d n f) (le : n ≤ m) :
      Cost d m f

@[simp] theorem shift_apply (i : Fin d) (a : ℝ) (x : Space d) (l : Fin d) :
    shift i a x l = x l + if l = i then a else 0 := rfl

@[simp] theorem turn_apply (i j : Fin d) (s : ℝ) (x : Space d) (l : Fin d) :
    turn i j s x l =
      if l = i then (3 * x i - s * 4 * x j) / 5
      else if l = j then (s * 4 * x i + 3 * x j) / 5
      else x l := rfl

theorem shift_zero (i : Fin d) : shift i 0 = id := by
  funext x
  ext l
  simp

theorem shift_add (i : Fin d) (a b : ℝ) :
    shift i (a+b) = shift i a ∘ shift i b := by
  funext x
  ext l
  by_cases hl : l = i <;> simp [hl]
  ring

theorem pair_add (i j : Fin d) (a b c e : ℝ) (x : Space d) :
    pair i j a b (pair i j c e x) = pair i j (a+c) (b+e) x := by
  ext l
  simp only [pair, shift_apply]
  split_ifs <;> ring

theorem turn_pair (h : i ≠ j) (s a b : ℝ) (x : Space d) :
    turn i j s (pair i j a b x) =
      pair i j ((3*a - s*4*b)/5) ((s*4*a + 3*b)/5) (turn i j s x) := by
  ext l
  by_cases hl : l = i
  · subst l
    simp [pair, h, h.symm]
    ring
  by_cases hj : l = j
  · subst l
    simp [pair, h, h.symm]
    ring
  simp [pair, hl, hj]

theorem cancel_turn (h : i ≠ j) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    LeftInverse (turn i j (-s)) (turn i j s) := by
  intro x
  ext l
  by_cases hl : l = i
  · subst l
    rcases hs with rfl | rfl <;> simp [h.symm] <;> ring
  by_cases hj : l = j
  · subst l
    rcases hs with rfl | rfl <;> simp [h.symm] <;> ring
  simp [hl, hj]

private theorem nat_shift (i : Fin d) (a : ℝ) (ha : a = 1 ∨ a = -1) (k : ℕ) :
    Cost d k (shift i (k*a)) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul, shift_zero]
    exact .empty
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, shift_add]
    exact ih.comp (.unit i a ha)

theorem int_shift (i : Fin d) (a : ℤ) : Cost d a.natAbs (shift i a) := by
  cases a with
  | ofNat a => simpa using nat_shift i 1 (.inl rfl) a
  | negSucc a => simpa using nat_shift i (-1) (.inr rfl) (a+1)

theorem cost_iter {f : Space d → Space d} (hf : Cost d 1 f) (k : ℕ) :
    Cost d k f^[k] := by
  induction k with
  | zero => exact .empty
  | succ k ih => exact ih.comp hf

def re (k : ℕ) (a : ℝ) : ℝ := a * (gauss k).1 / 5^k
def im (k : ℕ) (a : ℝ) : ℝ := a * (gauss k).2 / 5^k

theorem rotate_shift (h : i ≠ j) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (k : ℕ) (a : ℝ) (x : Space d) :
    (turn i j s)^[k] (shift i a x) =
      pair i j (re k a) (s * im k a) ((turn i j s)^[k] x) := by
  induction k with
  | zero => simp [pair, re, im, gauss, shift_zero]
  | succ k ih =>
    rw [iterate_succ_apply', ih, turn_pair h, iterate_succ_apply']
    congr 1
    · simp [re, im, gauss, pow_succ]
      rcases hs with rfl | rfl <;> ring
    · simp [re, im, gauss, pow_succ]
      ring

private theorem left (h : i ≠ j) (k : ℕ) (x : Space d) :
    (turn i j (-1))^[k+1] (turn i j 1 x) = (turn i j (-1))^[k] x := by
  rw [iterate_succ_apply, cancel_turn h (.inl rfl) x]

private theorem right (h : i ≠ j) (k : ℕ) (a : ℝ) (x : Space d) :
    turn i j 1 (shift i a ((turn i j (-1))^[k+1] x)) =
    (turn i j (-1))^[k] (pair i j (re (k+1) a) (im (k+1) a) x) := by
  have h₁ := (cancel_turn h (.inl rfl)).iterate k
  have h₂ : LeftInverse (turn i j 1) (turn i j (-1)) := by
    simpa using cancel_turn h (.inr rfl)
  have he := rotate_shift h (.inl rfl) (k+1) a ((turn i j (-1))^[k+1] x)
  rw [h₂.iterate (k+1) x, one_mul, iterate_succ_apply] at he
  rw [← he, h₁ _]

/-- At stage k only the central word has to be built. Its pre- and
post-rotations cancel in the next stage. -/
theorem middle (h : i ≠ j) {k : ℕ} {x y u v : ℤ} (he : Expansion k x y u v) :
    ∃ f, Cost d (u.natAbs + v.natAbs + 10*k) f ∧
      ∀ p : Space d, (turn i j (-1))^[k] (f ((turn i j (-1))^[k] p)) =
        pair i j (x / 5^k) (y / 5^k) p := by
  induction he with
  | base u v =>
    refine ⟨shift i u ∘ shift j v, ?_, ?_⟩
    · simpa only [mul_zero, add_zero] using (int_shift i u).comp (int_shift j v)
    · intro p
      simp [pair]
  | @step n x y l m u v a b ha hb hx hy prev ih =>
    obtain ⟨f, hf, he⟩ := ih
    have rr := Cost.rotation h 1 (.inl rfl)
    have w := (int_shift i b).comp (rr.comp (hf.comp (rr.comp (int_shift i a))))
    refine ⟨_, w.mono (by omega), fun p => ?_⟩
    simp only [comp_apply]
    rw [rotate_shift h (.inr rfl), left h, right h, he, pair_add, pair_add, hx, hy]
    congr 1
    · simp [re, pow_succ]
      ring
    · simp [im, pow_succ]
      ring

/-- A bound of four rotations and eight translation letters per digit
plus the integral residue. -/
theorem expanded (h : i ≠ j) {k : ℕ} {x y u v : ℤ} (he : Expansion k x y u v) :
    Cost d (u.natAbs + v.natAbs + 12*k) (pair i j (x / 5^k) (y / 5^k)) := by
  obtain ⟨f, hf, he⟩ := middle h he
  have rr := cost_iter (Cost.rotation h (-1) (.inr rfl)) k
  rw [← show (turn i j (-1))^[k] ∘ f ∘ (turn i j (-1))^[k] =
    pair i j (x / 5^k) (y / 5^k) from funext he]
  exact (rr.comp (hf.comp rr)).mono (by omega)

private theorem residue_bound {u x : ℤ} {k : ℕ}
    (hu : (5:ℤ)^k * |u| ≤ |x| + 8 * k * (5:ℤ)^k) :
    (u.natAbs : ℝ) ≤ |(x : ℝ)/5^k| + 8 * k := by
  have hr : (5:ℝ)^k * |(u:ℝ)| ≤ |(x:ℝ)| + 8 * k * (5:ℝ)^k := by
    exact_mod_cast hu
  rw [Nat.cast_natAbs, Int.cast_abs, abs_div, abs_of_pos (show (0:ℝ) < 5^k by positivity)]
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  linarith

/-- An explicit bound on the number of letters in an exact planar translation. -/
theorem plane (h : i ≠ j) (k : ℕ) (x y : ℤ) :
    ∃ n : ℕ, Cost d n (pair i j (x / 5^k) (y / 5^k)) ∧
      (n:ℝ) ≤ |(x:ℝ)/5^k| + |(y:ℝ)/5^k| + 28 * k := by
  obtain ⟨u, v, he, hu, hv⟩ := shortExpansion k x y
  refine ⟨_, expanded h he, ?_⟩
  push_cast
  linarith [residue_bound hu, residue_bound hv]

theorem coordinate (hd : 2 ≤ d) (i : Fin d) (k : ℕ) (x : ℤ) :
    ∃ n : ℕ, Cost d n (shift i (x / 5^k)) ∧
      (n:ℝ) ≤ |(x:ℝ)/5^k| + 28 * k := by
  letI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨n, hn, hb⟩ := plane hj.symm k x 0
  have he : pair i j (x / 5^k) ((0:ℤ) / (5:ℝ)^k) = shift i (x / 5^k) := by
    funext p
    simp [pair, shift_zero]
  rw [he] at hn
  exact ⟨n, hn, by simpa using hb⟩

private def partialShift (v : Space d) (s : Finset (Fin d)) (x : Space d) : Space d :=
  WithLp.toLp 2 fun i => x i + if i ∈ s then v i else 0

/-- Compose the coordinate words in the ambient space. -/
theorem translation (hd : 2 ≤ d) (k : ℕ) (v : Space d)
    (hv : ∀ i, ∃ z : ℤ, v i = z / 5^k) :
    ∃ n : ℕ, Cost d n (fun x => x + v) ∧ (n:ℝ) ≤ d * (‖v‖ + 28 * k) := by
  have aux (s : Finset (Fin d)) : ∃ n : ℕ, Cost d n (partialShift v s) ∧
      (n:ℝ) ≤ s.card * (‖v‖ + 28 * k) := by
    induction s using Finset.induction_on with
    | empty =>
      have he : partialShift v ∅ = id := by
        funext x
        ext i
        change x i + (if i ∈ (∅ : Finset _) then v i else 0) = x i
        simp
      rw [he]
      exact ⟨0, .empty, by simp⟩
    | @insert i s hi ih =>
      have he : partialShift v (insert i s) = shift i (v i) ∘ partialShift v s := by
        funext x
        ext l
        change x l + (if l ∈ insert i s then v l else 0) =
          x l + (if l ∈ s then v l else 0) + (if l = i then v i else 0)
        by_cases hl : l = i
        · subst l
          simp [hi]
        · simp [hl]
      obtain ⟨z, hz⟩ := hv i
      obtain ⟨m, hm, bm⟩ := coordinate hd i k z
      rw [← hz] at hm bm
      obtain ⟨n, hn, bn⟩ := ih
      rw [he]
      refine ⟨_, hm.comp hn, ?_⟩
      have h := PiLp.norm_apply_le v i
      rw [Real.norm_eq_abs] at h
      rw [Finset.card_insert_of_notMem hi]
      push_cast
      linarith
  have he : partialShift v Finset.univ = fun x => x + v := by
    funext x
    ext i
    change x i + (if i ∈ (Finset.univ : Finset _) then v i else 0) = x i + v i
    simp
  simpa only [he, Finset.card_univ, Fintype.card_fin] using aux Finset.univ

end WordUpper
#print axioms WordUpper.translation
