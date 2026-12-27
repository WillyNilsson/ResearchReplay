import Embeddings.Blocks
import Embeddings.Averages

/-!
# A coarse embedding with a contractive linear left inverse

Display the atom of x on a moving interval of copies. In the block of scale n
the atom carries x itself, provided the norm of x is at most n. The ℓ¹ sum
then has a contractive linear reading map recovering x exactly.
-/
noncomputable section
namespace Coarse

abbrev Sum (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A] :=
  lp (Block A) 1

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]

lemma read_summable (x : Sum A) : Summable fun i => (x i).val.2 :=
  (sum_norm x).summable.of_norm_bounded fun i => norm_snd_le (x i).val

def read : Sum A →ₗ[ℝ] A where
  toFun x := ∑' i, (x i).val.2
  map_add' x y := (read_summable x).tsum_add (read_summable y)
  map_smul' c x := (read_summable x).tsum_const_smul c

lemma read_le (x : Sum A) : ‖read x‖ ≤ ‖x‖ :=
  (read_summable x).hasSum.norm_le_of_bounded (sum_norm x)
    (fun i => norm_snd_le (x i).val)

def row (x : A) (i : ℕ) : Sum A := lp.single 1 i (mark i x)

lemma read_row (x : A) (i : ℕ) : read (row x i) = clip i x := by
  have ha := hasSum_single (f := fun z => ((row x i) z).val.2) i (fun z hz => by
    change ((lp.single (E := Block A) 1 i (mark i x)) z).val.2 = 0
    rw [lp.single_apply_ne _ _ _ hz]
    rfl)
  change ∑' z, (row x i z).val.2 = clip i x
  rw [ha.tsum_eq, row, lp.single_apply_self]
  rfl

lemma row_norm (x : A) (i : ℕ) : ‖row x i‖ ≤ max 1 ‖x‖ := by
  rw [row, lp.norm_single (by norm_num)]
  exact mark_norm i x

lemma row_dist (i : ℕ) {x y : A} (hx : ‖x‖ ≤ i) (hy : ‖y‖ ≤ i) :
    ‖row x i - row y i‖ ≤ ‖x-y‖ + 2 := by
  rw [row, row, ← lp.single_sub, lp.norm_single (by norm_num)]
  exact mark_dist i hx hy

def size (x : A) := ⌊‖x‖⌋₊ + 1

omit [NormedSpace ℝ A] [CompleteSpace A] in
lemma size_pos (x : A) : size x > 0 := Nat.succ_pos _

omit [NormedSpace ℝ A] [CompleteSpace A] in
lemma size_norm (x : A) : ‖x‖ ≤ size x := by
  rw [size, Nat.cast_add, Nat.cast_one]
  exact (Nat.lt_floor_add_one _).le

omit [NormedSpace ℝ A] [CompleteSpace A] in
lemma size_gap (x y : A) : (size y : ℝ) - size x ≤ ‖x-y‖ + 1 := by
  have hx := size_norm x
  have hy : (size y : ℝ) ≤ ‖y‖ + 1 := by
    rw [size, Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (norm_nonneg _)) _
  linarith [(abs_le.mp (abs_norm_sub_norm_le x y)).1]

def display (x : A) : Sum A := average (size x) (row x)

lemma read_display (x : A) : read (display x) = x := by
  let k := size x
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (size_pos x).ne'
  have he (i : ℕ) : read (row x (k+i)) = x := by
    rw [read_row, clip, if_pos]
    exact (size_norm x).trans (by exact_mod_cast show k ≤ k + i by omega)
  change read (average k (row x)) = x
  rw [average, window, map_smul, map_sum]
  simp only [he, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]
  exact inv_smul_smul₀ hk x

lemma display_lower (x y : A) : dist x y ≤ dist (display x) (display y) := by
  have h := read_le (display x - display y)
  rw [map_sub, read_display, read_display] at h
  rwa [dist_eq_norm, dist_eq_norm]

lemma display_upper_ordered (x y : A) (hxy : size x ≤ size y) :
    dist (display x) (display y) ≤ 5 * dist x y + 6 := by
  have he (i : ℕ) : ‖row x i‖ ≤ (size x : ℝ) :=
    (row_norm x i).trans (max_le (by exact_mod_cast size_pos x) (size_norm x))
  have hg := average_gap (size_pos x) hxy he
  rw [norm_sub_rev] at hg
  have hs : ‖average (size y) (row x) - average (size y) (row y)‖ ≤ ‖x-y‖ + 2 := by
    rw [average_sub]
    apply average_le (size_pos y)
    intro i hi
    exact row_dist i ((size_norm x).trans (by exact_mod_cast hxy.trans hi))
      ((size_norm y).trans (by exact_mod_cast hi))
  rw [dist_eq_norm, dist_eq_norm, display, display]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (average (size y) (row x)) _).trans
  linarith [size_gap x y]

lemma display_upper (x y : A) : dist (display x) (display y) ≤ 5 * dist x y + 6 := by
  rcases le_total (size x) (size y) with h | h
  · exact display_upper_ordered x y h
  · rw [dist_comm, dist_comm x y]
    exact display_upper_ordered y x h

end Coarse
