import LpO.Strip

/-!
# Sampling all vertices of the grid with one label assignment
-/
noncomputable section
open scoped ENNReal
namespace LpO

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {k n m : ℕ} {C : ℝ} {f : X → Seq p}

theorem inside_up {x : Site k} (h : Inside m x) (i : Fin k)
    {t : ℕ} (ht : t ≤ 3*m) : Inside m (Function.update x i t) := by
  intro j
  by_cases hj : j = i
  · subst j; simpa using ht
  · simpa [hj] using h j

theorem corner_inside (x : Box k (3*m)) (e : Bits k) : Inside m (corner x e) := by
  intro j
  have := (x j).isLt
  unfold corner
  cases h : e j <;> simp

theorem corner_moves (x : Box k (3*m)) (e : Bits k) (j : Fin k) :
    loc x j ≤ corner x e j ∧ corner x e j ≤ loc x j + 1 := by
  unfold corner loc
  cases h : e j <;> simp

theorem sample {r : ℝ} (S : Strip X r k) (hr : 2 < r) (hp : 2 ≤ p.toReal)
    (hn : 0 < n) (hm : 0 < m) (hk : (k:ℝ) ≤ 2*(n:ℝ)^r)
    (hc : ∀ x y, dist x y ≤ 6 → dist (f x) (f y) ≤ C)
    (hs : ∀ x y, dist x y = Strip.reach m n → 2*C+1 < dist (f x) (f y)) :
    ∃ G : Site k → Seq p,
      Grid G (3*m) C (width m * C^p.toReal+1) := by
  let F := fun u ↦ f (S.base m n u)
  have hb (u : Labels) : ‖F u‖ ≤ ‖f 0‖ + width m * C := by
    suffices he : ∀ l : ℕ, ‖f (∑ j ∈ Finset.range l, S.column m n j u)‖ ≤ ‖f 0‖ + l*C from
      he (width m)
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      let a := ∑ j ∈ Finset.range l, S.column m n j u
      have hh := hc (a+S.column m n l u) a (by
        rw [dist_eq_norm,add_sub_cancel_left]
        exact (S.column_le hr hn hm hk u l).trans (by norm_num))
      rw [dist_eq_norm] at hh
      rw [Finset.sum_range_succ,Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact le_trans (norm_le_norm_sub_add _ (f a)) (by
        change ‖f (a + S.column m n l u) - f a‖ + ‖f a‖ ≤ _
        exact (add_le_add hh ih).trans_eq (add_comm _ _))
  have he : Before (k*width m) F :=
    fun u v huv ↦ congrArg f (S.base_before m n u v huv)
  have hb' (u v : Labels) (t : Fin (width m)) (hh : Same (k*width m) (color m hm) t u v) :
      en (F u) (F v) ≤ C^p.toReal := by
    rw [en,← dist_eq_norm]
    exact Real.rpow_le_rpow dist_nonneg
      (hc _ _ (S.one_column hr hn hm hk u v t hh)) (by linarith)
  have hp' : 0 < p.toReal := by linarith
  obtain ⟨z,u,hu,hz⟩ := blocks hp' hb he hb' zero_lt_one
    (fun x : Box k (3*m+1) ↦ slot m (loc x))
    (fun x ↦ slot_ok hm (fun i ↦ Nat.le_of_lt_succ (x i).isLt))
  let G := fun x ↦ f (S.site m n u x) - z
  have hnear (x y : Site k) (hx : Inside m x) (hy : Inside m y)
      (h : ∀ i, y i ≤ x i ∧ x i ≤ y i+1) : dist (G x) (G y) ≤ C := by
    unfold G
    rw [dist_sub_right]
    exact hc _ _ (S.near hr hn hm hk hu hx hy h)
  refine ⟨G,?_⟩
  have hl (x : Box k (3*m)) : Inside m (loc x) := fun i ↦ (x i).isLt.le
  constructor
  · intro x e
    let y : Box k (3*m+1) := fun i ↦ ⟨corner x e i,Nat.lt_succ_of_le (corner_inside x e i)⟩
    simpa only [Fintype.card_fin] using hz y
  · exact fun x e ↦ hnear _ _ (corner_inside x e) (hl x) (corner_moves x e)
  · intro x i e t ht
    apply hnear _ _ (inside_up (corner_inside x e) i ht) (inside_up (hl x) i ht)
    intro j
    by_cases hj : j = i
    · subst j; simp
    · simpa [hj] using corner_moves x e j
  · intro x i
    unfold G
    rw [dist_sub_right]
    apply hs
    exact S.far hr hm hu (inside_up (hl x) i le_rfl) (inside_up (hl x) i (Nat.zero_le _)) i
      (by simp) (by simp) (fun j hj ↦ by simp [hj])

end LpO
