import Kalton.Approximation

/-!
# A metric from finite levels
The key asymmetric triangle inequality lets us take an infimum over
levels. The resulting metric loses at most a factor of three.
-/
noncomputable section
open Set Topology Filter Metric

namespace Kalton
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Level
variable (L : Level (Ball E))

def One (x y : E) (r : ℝ) : Prop :=
  ∀ c ∈ L.cells, ∀ f ∈ c.carrier, |ev f x - ev c.point y| ≤ r

def Small (x : E) (r : ℝ) : Prop :=
  ∀ c ∈ L.cells, ∀ f ∈ c.carrier, |ev f x - ev c.point x| ≤ r

def values (x y : E) : Set ℝ :=
  {t | ∃ c ∈ L.cells, ∃ f ∈ c.carrier,
    t = |ev f x - ev c.point y| ∨ t = |ev f y - ev c.point x|}

def cost (x y : E) : ℝ := sSup (L.values x y)

theorem values_nonempty (x y : E) : (L.values x y).Nonempty := by
  obtain ⟨f, _⟩ := norming x
  obtain ⟨c, hc, hf⟩ := L.cover f
  exact ⟨_, c, hc, f, hf, Or.inl rfl⟩

theorem values_bounded (x y : E) : BddAbove (L.values x y) := by
  refine ⟨‖x‖ + ‖y‖, ?_⟩
  rintro t ⟨c, _, f, _, rfl | rfl⟩
  · exact (abs_sub _ _).trans (add_le_add (ev_le f x) (ev_le c.point y))
  · rw [add_comm]
    exact (abs_sub _ _).trans (add_le_add (ev_le f y) (ev_le c.point x))

theorem left (x y : E) : L.One x y (L.cost x y) :=
  fun c hc f hf ↦ le_csSup (L.values_bounded x y) ⟨c, hc, f, hf, Or.inl rfl⟩

theorem right (x y : E) : L.One y x (L.cost x y) :=
  fun c hc f hf ↦ le_csSup (L.values_bounded x y) ⟨c, hc, f, hf, Or.inr rfl⟩

theorem le_cost_bound {x y : E} {r : ℝ} (h : L.One x y r) (g : L.One y x r) :
    L.cost x y ≤ r := by
  apply csSup_le (L.values_nonempty x y)
  rintro t ⟨c, hc, f, hf, rfl | rfl⟩
  · exact h c hc f hf
  · exact g c hc f hf

theorem cost_comm (x y : E) : L.cost x y = L.cost y x :=
  le_antisymm (L.le_cost_bound (L.right y x) (L.left y x))
    (L.le_cost_bound (L.right x y) (L.left x y))

theorem lower (x y : E) : ‖x - y‖ / 3 ≤ L.cost x y := by
  obtain ⟨f, h⟩ := norming_sub x y
  obtain ⟨c, hc, hf⟩ := L.cover f
  have a := (abs_le.mp (L.left x y c hc f hf)).2
  have b := (abs_le.mp (L.left x y c hc c.point c.mem)).1
  have d := (abs_le.mp (L.right x y c hc f hf)).1
  linarith

theorem upper_one {x y : E} {ε : ℝ} (h : L.Small y ε) : L.One x y (‖x-y‖ + ε) := by
  intro c hc f hf
  exact (abs_sub_le _ (ev f y) _).trans (add_le_add (ev_sub_le f x y) (h c hc f hf))

theorem upper {x y : E} {ε : ℝ} (hx : L.Small x ε) (hy : L.Small y ε) :
    L.cost x y ≤ ‖x-y‖ + ε := by
  apply L.le_cost_bound (L.upper_one hy)
  rw [norm_sub_rev]
  exact L.upper_one hx

theorem triangle {M : Level (Ball E)} (h : Refines L M) (x y z : E) :
    L.cost x z ≤ L.cost x y + M.cost y z := by
  apply L.le_cost_bound
  · intro c hc f hf
    obtain ⟨d, hd, he⟩ := (h c hc).1
    have a := M.left y z d hd d.point d.mem
    rw [he] at a
    exact (abs_sub_le _ (ev c.point y) _).trans (add_le_add (L.left x y c hc f hf) a)
  · intro c hc f hf
    obtain ⟨d, hd, hfd, hdc⟩ := (h c hc).2 f hf
    rw [add_comm]
    exact (abs_sub_le _ (ev d.point y) _).trans
      (add_le_add (M.right y z d hd f hfd) (L.right x y c hc d.point (hdc d.mem)))

end Level

namespace System
variable (S : System E)

/-- The new distance, defined on the original underlying set. -/
def rho (x y : E) : ℝ := ⨅ n, (S.level n).cost x y

theorem lower (x y : E) : ‖x - y‖ / 3 ≤ S.rho x y :=
  le_ciInf (fun n ↦ (S.level n).lower x y)

theorem le_level (x y : E) (n : ℕ) : S.rho x y ≤ (S.level n).cost x y := by
  apply ciInf_le
  refine ⟨‖x - y‖ / 3, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact (S.level i).lower x y

theorem small (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (S.level n).Small x ε := S.weak x ε hε

theorem upper (x y : E) : S.rho x y ≤ ‖x - y‖ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, hx, hy⟩ := ((S.small x hε).and (S.small y hε)).exists
  exact (S.le_level x y n).trans ((S.level n).upper hx hy)

theorem comm (x y : E) : S.rho x y = S.rho y x := by
  unfold rho
  exact iInf_congr (fun n ↦ (S.level n).cost_comm x y)

theorem approx {x y : E} {t : ℝ} (h : S.rho x y < t) :
    ∃ n, (S.level n).cost x y < t :=
  exists_lt_of_ciInf_lt h

theorem levels_triangle (x y z : E) (i j : ℕ) :
    S.rho x z ≤ (S.level i).cost x y + (S.level j).cost y z := by
  rcases le_total i j with hij | hji
  · exact (S.le_level x z i).trans ((S.level i).triangle (S.refines i j hij) x y z)
  · rw [S.comm x z, (S.level i).cost_comm x y, (S.level j).cost_comm y z, add_comm]
    exact (S.le_level z x j).trans ((S.level j).triangle (S.refines j i hji) z y x)

theorem triangle (x y z : E) : S.rho x z ≤ S.rho x y + S.rho y z := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨i, hi⟩ := S.approx (show S.rho x y < S.rho x y + ε/2 by linarith)
  obtain ⟨j, hj⟩ := S.approx (show S.rho y z < S.rho y z + ε/2 by linarith)
  linarith [S.levels_triangle x y z i j]

theorem self (x : E) : S.rho x x = 0 := by
  have h := S.lower x x
  have g := S.upper x x
  rw [sub_self, norm_zero] at h g
  linarith

theorem sep {x y : E} (h : S.rho x y = 0) : x = y := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  linarith [S.lower x y, norm_nonneg (x - y)]

/-- A new metric structure. It is intentionally not a global instance. -/
def metric : MetricSpace E where
  dist := S.rho
  dist_self := S.self
  dist_comm := S.comm
  dist_triangle := S.triangle
  eq_of_dist_eq_zero := S.sep

end System
end Kalton
