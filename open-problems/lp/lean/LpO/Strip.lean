import LpO.Slots
import LpO.Blocks

/-!
# Input configurations
A strip is a finite p-sum of countably infinite Hilbert rows.
Only its named basis vectors and finite linear combinations are used.
-/
noncomputable section
open Finset
namespace LpO

structure Strip (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (p : ℝ) (k : ℕ) where
  v : Fin k → ℕ → X
  law : ∀ (s : Finset ℕ) (u : Fin k → ℕ → ℕ),
    (∀ i, Set.InjOn (u i) (↑s)) → ∀ c : Fin k → ℕ → ℝ,
      ‖∑ i, ∑ j ∈ s, c i j • v i (u i j)‖ ^ p =
        ∑ i, (∑ j ∈ s, (c i j)^2)^(p/2)

namespace Strip
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {p : ℝ} {k n m : ℕ}

theorem sq_half {a : ℝ} (ha : 0 ≤ a) (p : ℝ) : (a^2)^(p/2) = a^p := by
  rw [← Real.rpow_natCast_mul ha, show ((2:ℕ):ℝ)*(p/2) = p by push_cast; ring]

omit [NormedSpace ℝ X] in
theorem limit_sum (hp : 2 < p) (hn : 0 < n) (hk : (k:ℝ) ≤ 2*(n:ℝ)^p)
    {a : ℝ} (ha : 0 ≤ a) {u : X} {b : Fin k → ℝ}
    (h : ‖u‖^p = ∑ i, (b i)^(p/2))
    (hb : ∀ i, 0 ≤ b i ∧ b i ≤ (a/(n:ℝ))^2) :
    ‖u‖ ≤ 2*a := by
  have hp' : 0 < p := by linarith
  have hn' : 0 < (n:ℝ) := by positivity
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp').mp
  rw [h, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) ha]
  calc
    _ ≤ ∑ _ : Fin k, ((a/(n:ℝ))^2)^(p/2) :=
      sum_le_sum fun i _ ↦ Real.rpow_le_rpow (hb i).1 (hb i).2 (by linarith)
    _ = (k:ℝ)*(a^p/(n:ℝ)^p) := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sq_half (by positivity),
        Real.div_rpow ha hn'.le]
    _ ≤ (2*(n:ℝ)^p)*(a^p/(n:ℝ)^p) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    _ = 2*a^p := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.self_le_rpow_of_one_le (by norm_num) (by linarith)) (by positivity)

variable (S : Strip X p k)

def column (m n j : ℕ) (u : Labels) :=
  ∑ i : Fin k, wgt m n 0 j • S.v i (u (width m*i+j))

theorem column_le (hp : 2 < p) (hn : 0 < n) (hm : 0 < m)
    (hk : (k:ℝ) ≤ 2*(n:ℝ)^p) (u : Labels) (j : ℕ) :
    ‖S.column m n j u‖ ≤ 2 := by
  have hu (i : Fin k) : Set.InjOn (fun a : ℕ ↦ u (width m*i+a)) (↑({j}:Finset ℕ)) := by
    simp
  have he := S.law {j} _ hu (fun _ a ↦ wgt m n 0 a)
  simp only [sum_singleton] at he
  have hh := limit_sum hp hn hk (a := 1) zero_le_one he (fun i ↦
    ⟨sq_nonneg _,pow_le_pow_left₀ (wgt_nn _ _ _ _) (wgt_max hm n 0 j) 2⟩)
  simpa only [mul_one] using hh

def base (m n : ℕ) (u : Labels) := ∑ j ∈ range (width m), S.column m n j u

theorem base_bound (hp : 2 < p) (hn : 0 < n) (hm : 0 < m)
    (hk : (k:ℝ) ≤ 2*(n:ℝ)^p) (u : Labels) : ‖S.base m n u‖ ≤ width m * (2:ℝ) := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun j _ ↦ S.column_le hp hn hm hk u j)).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]

theorem base_before (m n : ℕ) : Before (k*width m) (S.base m n) := by
  intro u v huv
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro i _
  rw [huv _ (index_lt i.isLt (mem_range.mp hj))]

theorem one_column (hp : 2 < p) (hn : 0 < n) (hm : 0 < m)
    (hk : (k:ℝ) ≤ 2*(n:ℝ)^p) (u v : Labels) (t : Fin (width m))
    (h : Same (k*width m) (color m hm) t u v) :
    dist (S.base m n u) (S.base m n v) ≤ 6 := by
  have he (j : ℕ) (hj : j ∈ range (width m)) (hne : j ≠ t) :
      S.column m n j u - S.column m n j v = 0 := by
    apply sub_eq_zero.mpr
    apply sum_congr rfl
    intro i _
    have hj' := mem_range.mp hj
    have hc : color m hm (width m*i+j) ≠ t := by
      rw [color_eq hm i hj']
      exact fun he ↦ hne (congrArg Fin.val he)
    rw [h _ (index_lt i.isLt hj') hc]
  rw [dist_eq_norm,base,base,← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem (t:ℕ) (mem_range.mpr t.isLt) he]
  exact (norm_sub_le _ _).trans ((add_le_add (S.column_le hp hn hm hk u _)
    (S.column_le hp hn hm hk v _)).trans (by norm_num))

def site (m n : ℕ) (u : Labels) (x : Site k) := S.base m n (u ∘ slot m x)

theorem site_sum (hm : 0 < m) (n : ℕ) (u : Labels) {x : Site k} (hx : Inside m x) :
    S.site m n u x = ∑ i, ∑ j ∈ range (2*width m),
      wgt m n (x i) j • S.v i (u (2*width m*i+j)) := by
  unfold site base column
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← shift_sum (fun j ↦ S.v i (u (2*width m*i+j))) n (hx i)]
  apply sum_congr rfl
  intro j hj
  rw [Function.comp_apply,slot_eq hm x i (mem_range.mp hj)]

theorem site_diff (hm : 0 < m) (n : ℕ) {u : Labels}
    (hu : ∀ i j, i < j → j < k*(2*width m) → u i < u j)
    {x y : Site k} (hx : Inside m x) (hy : Inside m y) :
    ‖S.site m n u x - S.site m n u y‖^p =
      ∑ i, (∑ j ∈ range (2*width m),
        (wgt m n (x i) j - wgt m n (y i) j)^2)^(p/2) := by
  rw [S.site_sum hm n u hx,S.site_sum hm n u hy]
  simp only [← Finset.sum_sub_distrib,← sub_smul]
  exact S.law _ _ (inc_row hu) (fun i j ↦ wgt m n (x i) j - wgt m n (y i) j)

theorem near (hp : 2 < p) (hn : 0 < n) (hm : 0 < m)
    (hk : (k:ℝ) ≤ 2*(n:ℝ)^p) {u : Labels}
    (hu : ∀ i j, i < j → j < k*(2*width m) → u i < u j)
    {x y : Site k} (hx : Inside m x) (hy : Inside m y)
    (h : ∀ i, y i ≤ x i ∧ x i ≤ y i+1) :
    dist (S.site m n u x) (S.site m n u y) ≤ 6 := by
  rw [dist_eq_norm,show (6:ℝ)=2*3 by norm_num]
  exact limit_sum hp hn hk (by norm_num : (0:ℝ) ≤ 3) (S.site_diff hm n hu hx hy)
    (fun i ↦ ⟨sum_nonneg fun _ _ ↦ sq_nonneg _,near_sq hm hn (Or.inr (h i))⟩)

def reach (m n : ℕ) := Real.sqrt
  (∑ j ∈ range (2*width m), (wgt m n (3*m) j - wgt m n 0 j)^2)

theorem reach_lower (hm : 0 < m) (n : ℕ) : (m:ℝ)/n ≤ reach m n := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ (m:ℝ)/n)]
  exact Real.sqrt_le_sqrt (far_sq hm)

theorem far (hp : 2 < p) {n : ℕ} (hm : 0 < m) {u : Labels}
    (hu : ∀ i j, i < j → j < k*(2*width m) → u i < u j)
    {x y : Site k} (hx : Inside m x) (hy : Inside m y)
    (i : Fin k) (h₁ : x i = 3*m) (h₂ : y i = 0)
    (hh : ∀ j, j ≠ i → x j = y j) :
    dist (S.site m n u x) (S.site m n u y) = reach m n := by
  have hp' : 0 < p := by linarith
  have hs : 0 ≤ reach m n := Real.sqrt_nonneg _
  rw [dist_eq_norm]
  apply (Real.rpow_left_inj (norm_nonneg _) hs hp'.ne').mp
  rw [S.site_diff hm n hu hx hy,sum_eq_single_of_mem i (mem_univ i)]
  · rw [h₁,h₂,← sq_half hs p,reach,Real.sq_sqrt (by positivity)]
  · intro j _ hj
    simp [hh j hj,Real.zero_rpow (by linarith : p/2 ≠ 0)]

end Strip
end LpO
