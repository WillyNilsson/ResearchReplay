import WSC.Targets

/-!
# A quantitative inequality on all balls

The radius of the outer test is a fixed positive fraction of the
radius of the ball. The small test can take place at any positive
scale. Neither continuity nor injectivity is needed.
-/
noncomputable section
open Set Filter NormedSpace
namespace WSC
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]

def Small (f : E → Y) (R ε r : ℝ) : Prop :=
  ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → dist x y < ε → dist (f x) (f y) ≤ r

def Large (f : E → Y) (R δ s : ℝ) : Prop :=
  ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → R*δ ≤ dist x y → s ≤ dist (f x) (f y)

variable {f : E → Y} {R ε r s : ℝ}

/-- Walking in equal steps on a radial segment. -/
theorem Small.bounded (h : Small f R ε r) (hε : 0 < ε) {x : E} (hx : ‖x‖ ≤ R)
    {n : ℕ} (hn : R < n * ε) :
    dist (f 0) (f x) ≤ (n : ℝ) * r := by
  have hn0 : 0 < (n : ℝ) := pos_of_mul_pos_left ((norm_nonneg x).trans_lt (hx.trans_lt hn)) hε.le
  let v := (n : ℝ)⁻¹ • x
  have hv : ‖v‖ < ε := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn0)]
    exact (inv_mul_lt_iff₀ hn0).mpr (hx.trans_lt hn)
  have he : (n : ℝ) • v = x := smul_inv_smul₀ hn0.ne' _
  have hh (k : ℕ) (hk : k ≤ n) : ‖(k : ℝ) • v‖ ≤ R := by
    have hu : ‖(n : ℝ) • v‖ ≤ R := by rw [he]; exact hx
    apply le_trans _ hu
    rw [norm_smul (k : ℝ) v,norm_smul (n : ℝ) v,Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (norm_nonneg _)
  have H (k : ℕ) (hk : k ≤ n) : dist (f 0) (f ((k : ℝ) • v)) ≤ (k : ℝ) * r := by
    induction k with
    | zero => simp
    | succ k ih =>
      apply (dist_triangle _ (f ((k : ℝ) • v)) _).trans
      have hl := Nat.le_of_succ_le hk
      have step := h _ _ (hh k hl) (hh (k+1) hk) (by
        rw [Nat.cast_succ,add_smul,one_smul,dist_self_add_right]
        exact hv)
      convert add_le_add (ih hl) step using 1
      rw [Nat.cast_succ,add_mul,one_mul]
  simpa only [he] using H n le_rfl

theorem Small.bounded_image (h : Small f R ε r) (hε : 0 < ε) :
    ∃ M, ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → dist (f x) (f y) ≤ M := by
  obtain ⟨n,hn⟩ := exists_nat_gt (R/ε)
  rw [div_lt_iff₀ hε] at hn
  refine ⟨(n : ℝ)*r + (n : ℝ)*r,fun x y hx hy ↦ ?_⟩
  apply (dist_triangle _ (f 0) _).trans
  rw [dist_comm (f x) (f 0)]
  exact add_le_add (h.bounded hε hx hn) (h.bounded hε hy hn)

def point (x : ℕ → E) (R : ℝ) (a : Trace) : E :=
  if mass a = 1 then R • avg x a else 0

variable {x : ℕ → E} {w : Bidual E} {δ : ℝ}

theorem point_norm (hx : Escapes x w δ) (hR : 0 < R) (a : Trace) :
    ‖point x R a‖ ≤ R := by
  unfold point
  split
  · next ha =>
    rw [norm_smul,Real.norm_of_nonneg hR.le]
    exact mul_le_of_le_one_right hR.le ((avg_norm hx.unit a).trans ha.le)
  · simpa using hR.le

theorem point_dist (x : ℕ → E) (hR : 0 < R) {a b : Trace} (ha : mass a = 1)
    (hb : mass b = 1) :
    dist (point x R a) (point x R b) = R * dist (avg x a) (avg x b) := by
  rw [point,point, if_pos ha,if_pos hb,dist_eq_norm,← smul_sub,norm_smul,
    Real.norm_of_nonneg hR.le,dist_eq_norm]

theorem Escapes.ratio {C : ℝ} (hc : Control Y C) (hx : Escapes x w δ)
    (hR : 0 < R) (hε : 0 < ε) (hr : Small f R ε r) (hs : Large f R δ s) :
    s ≤ C*r := by
  by_contra! h
  let e := ε/R/6
  have he : 0 < e := by unfold e; positivity
  obtain ⟨T,ht⟩ := hx.plan he he
  let u := point x R
  let g := f ∘ u
  obtain ⟨M,hM⟩ := hr.bounded_image hε
  obtain ⟨D,hd,hD,hf⟩ := hc g M (fun a b ↦ hM _ _ (point_norm hx hR a) (point_norm hx hR b))
  have hm := ht.mono fun _ ha ↦ ha.1
  have hfar : Far D r (T.run []) (T.run []) := by
    apply hf _ _ _ h
    filter_upwards [hm] with a ha
    filter_upwards [hm,hx.late_far hm (avg x a)] with b hb he'
    apply hs _ _ (point_norm hx hR a) (point_norm hx hR b)
    rw [point_dist x hR ha hb]
    exact mul_le_mul_of_nonneg_left he' hR.le
  obtain ⟨a,b,ha,hb,hg,hclose⟩ := hx.close he ht hd hfar
  apply (hg.trans_le (hD a b)).not_ge
  apply hr _ _ (point_norm hx hR a) (point_norm hx hR b)
  rw [point_dist x hR ha hb,mul_comm,← lt_div_iff₀ hR]
  unfold e at hclose he
  linarith

/-- The same fraction works for all controlled targets, maps and scales. -/
theorem obstruction [CompleteSpace E] (hn : ¬SequentiallyComplete E) :
    ∃ δ > 0, ∀ {Y : Type*} [MetricSpace Y] {C : ℝ}, Control Y C →
      ∀ (f : E → Y) (R ε r s : ℝ), 0 < R → 0 < ε →
         Small f R ε r → Large f R δ s → s ≤ C*r := by
  obtain ⟨x,w,δ,hx⟩ := escaping hn
  refine ⟨δ,hx.pos,?_⟩
  intro Z _ C hc g B e u v hB he hu hv
  exact hx.ratio hc hB he hu hv

end WSC
