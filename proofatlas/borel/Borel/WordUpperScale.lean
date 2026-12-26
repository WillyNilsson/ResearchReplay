import Borel.WordUpper

/-!
# Rescale a whole motion only once

An n-letter word sends zero to a vector with norm at most n and denominator
dividing 5^n. Its homogeneous part still costs at most n letters. Thus
conjugation of the whole word by 5^(-k) costs at most n + d (29n + 28k).
-/

open Function
noncomputable section
namespace WordUpper

variable {d n m : ℕ} {i j : Fin d} {f g : Space d → Space d}

private theorem lower_comp (hf : WordLower.Word d n f) (hg : WordLower.Word d m g) :
    WordLower.Word d (n+m) (f ∘ g) := by
  induction hf with
  | start => simpa only [zero_add, id_comp]
  | @step n f q _ hq ih =>
    rw [Nat.add_right_comm n 1 m, comp_assoc]
    exact .step ih hq

/-- All the short words constructed here satisfy the hypotheses of the
lower bound on denominator growth. -/
theorem Cost.word (hf : Cost d n f) : WordLower.Word d n f := by
  induction hf with
  | empty => exact .start
  | unit i a ha =>
    refine WordLower.Word.step (f := id) (g := shift i a) .start ?_
    intro l
    by_cases h : l = i
    · subst l
      rcases ha with rfl | rfl
      · exact ⟨i, i, 5, 0, 5, fun x => by simp; ring⟩
      · exact ⟨i, i, 5, 0, -5, fun x => by simp; ring⟩
    · exact ⟨l, l, 5, 0, 0, fun x => by simp [h]⟩
  | @rotation i j h s hs =>
    refine WordLower.Word.step (f := id) (g := turn i j s) .start ?_
    rcases hs with rfl | rfl
    · exact WordLower.rotation i j 4 (fun x => by simp)
        (fun x => by simp [h.symm]; ring) (fun l a b x => by simp [a, b])
    · exact WordLower.rotation i j (-4) (fun x => by simp)
        (fun x => by simp [h.symm]; ring) (fun l a b x => by simp [a, b])
  | comp _ _ ih ig => exact lower_comp ih ig
  | mono _ h ih => exact WordLower.pad ih h

private theorem denominator (hf : WordLower.Word d n f) :
    ∀ i, ∃ z : ℤ, (5:ℝ)^n * f 0 i = z := by
  induction hf with
  | start => exact fun _ => ⟨0, by simp⟩
  | @step n f g _ hg ih =>
    intro i
    obtain ⟨j, k, a, b, c, he⟩ := hg i
    obtain ⟨z, hz⟩ := ih j
    obtain ⟨w, hw⟩ := ih k
    refine ⟨a*z + b*w + c*5^n, ?_⟩
    rw [comp_apply, pow_succ (5:ℝ) n, mul_assoc, he]
    push_cast
    rw [← hz, ← hw]
    ring

private theorem turn_norm (h : i ≠ j) {s : ℝ} (hs : s = 1 ∨ s = -1) (x : Space d) :
    ‖turn i j s x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  let S := (Finset.univ : Finset (Fin d))
  have hi : i ∈ S := Finset.mem_univ _
  have hj : j ∈ S.erase i := Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi,
    ← Finset.add_sum_erase _ _ hj, ← Finset.add_sum_erase _ _ hj,
    ← add_assoc, ← add_assoc]
  congr 1
  · rcases hs with rfl | rfl <;> simp only [turn_apply, h.symm, ↓reduceIte, Real.norm_eq_abs, sq_abs] <;> ring
  · apply Finset.sum_congr rfl
    intro l hl
    obtain ⟨lj, l'⟩ := Finset.mem_erase.mp hl
    obtain ⟨li, _⟩ := Finset.mem_erase.mp l'
    simp [li, lj]

private theorem shift_norm (i : Fin d) {a : ℝ} (ha : a = 1 ∨ a = -1) (x : Space d) :
    ‖shift i a x‖ ≤ ‖x‖ + 1 := by
  let v := shift i a 0
  have he : shift i a x = x + v := by
    ext l
    change x l + (if l = i then a else 0) = x l + shift i a 0 l
    simp
  have hv : ‖v‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    rcases ha with rfl | rfl <;> simp [v, apply_ite]
  rw [he, ← hv]
  exact norm_add_le x v

theorem Cost.norm (hf : Cost d n f) (x : Space d) : ‖f x‖ ≤ ‖x‖ + n := by
  induction hf generalizing x with
  | empty => simp
  | unit i _ ha => simpa using shift_norm i ha x
  | rotation h _ hs => simp [turn_norm h hs]
  | @comp n m f g _ _ ih ig =>
    rw [comp_apply, Nat.cast_add]
    linarith [ih (g x), ig x]
  | mono _ h ih => exact (ih x).trans (by gcongr)

/-- The linear component is obtained by deleting translation letters. -/
theorem Cost.linear (hf : Cost d n f) :
    ∃ u, Cost d n u ∧ ∀ (c : ℝ) (x y : Space d), f (c • x + y) = c • u x + f y := by
  induction hf with
  | empty => exact ⟨id, .empty, fun _ _ _ => rfl⟩
  | unit i _ ha =>
    refine ⟨id, Cost.empty.mono (by decide), fun c x y => ?_⟩
    ext l
    simp [add_assoc]
  | @rotation i j h s hs =>
    refine ⟨turn i j s, .rotation h s hs, fun c x y => ?_⟩
    ext l
    simp only [turn_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  | comp _ _ ih ig =>
    obtain ⟨u, hu, he⟩ := ih
    obtain ⟨v, hv, he'⟩ := ig
    exact ⟨_, hu.comp hv, fun c x y => by rw [comp_apply, he', he]; rfl⟩
  | mono _ h ih =>
    obtain ⟨u, hu, he⟩ := ih
    exact ⟨u, hu.mono h, he⟩

/-- Linear-cost conjugation by shrinkage by 5^k. -/
theorem Cost.rescale (hd : 2 ≤ d) (hf : Cost d n f) (k : ℕ) :
    ∃ l : ℕ, Cost d l (fun x => ((5:ℝ) ^ k)⁻¹ • f ((5:ℝ) ^ k • x)) ∧
      (l:ℝ) ≤ n + d * (29 * n + 28 * k) := by
  let v := ((5:ℝ)^k)⁻¹ • f 0
  have hv : ∀ i, ∃ z : ℤ, v i = z / 5^(n+k) := by
    intro i
    obtain ⟨z, hz⟩ := denominator hf.word i
    refine ⟨z, ?_⟩
    change ((5:ℝ)^k)⁻¹ * f 0 i = _
    rw [← hz, pow_add]
    field_simp
  have b : ‖v‖ ≤ n := by
    have le : ‖f 0‖ ≤ n := by simpa using hf.norm 0
    have hn : 1 ≤ (5:ℝ)^k := one_le_pow₀ (by norm_num)
    unfold v
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hn)).trans le
  obtain ⟨u, hu, he⟩ := hf.linear
  obtain ⟨m, hm, bm⟩ := translation hd (n+k) v hv
  have eq : (fun x => ((5:ℝ)^k)⁻¹ • f ((5:ℝ)^k • x)) = (fun y => y + v) ∘ u := by
    funext x
    have he' := he ((5:ℝ)^k) x 0
    rw [add_zero] at he'
    rw [he', smul_add, inv_smul_smul₀ (by positivity : (5:ℝ)^k ≠ 0)]
    rfl
  rw [eq]
  refine ⟨_, hm.comp hu, ?_⟩
  rw [Nat.cast_add] at bm ⊢
  nlinarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) d)]

end WordUpper
#print axioms WordUpper.Cost.rescale
