import WSC.Main

/-!
# Single-interval and exact sphere separation

Even separation on any nonempty interval of distances has the same
upper bound. Moving one endpoint then treats an exact sphere at a
cost of one further small-scale expansion.
-/
noncomputable section
open Set Filter NormedSpace Topology
namespace WSC
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace Y]
variable {x : ℕ → E} {w : Bidual E} {δ : ℝ} {T : Plan}

theorem Escapes.scale (hx : Escapes x w δ) (hm : ∀ᶠ i in T.run [], mass i = 1)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ R : ℝ, 0 < R ∧ R ≤ b/δ ∧
      ∀ᶠ i in T.run [], ∀ᶠ j in T.run [], dist (point x R i) (point x R j) ∈ Ioo a b := by
  let U := T.run []
  let d := fun i j ↦ dist (point x 1 i) (point x 1 j)
  have bd (i j : Trace) : d i j ∈ Icc 0 2 := by
    refine ⟨dist_nonneg,?_⟩
    rw [show (2 : ℝ) = 1 + 1 by norm_num]
    exact (dist_le_norm_add_norm _ _).trans
      (add_le_add (point_norm hx zero_lt_one i) (point_norm hx zero_lt_one j))
  choose y hy ty using fun i ↦ Kalton.bounded_limit U (bd i)
  obtain ⟨t,_,ht⟩ := Kalton.bounded_limit U hy
  have htδ : δ ≤ t := by
    apply ge_of_tendsto ht
    filter_upwards [hm] with i hi
    apply ge_of_tendsto (ty i)
    filter_upwards [hm,hx.late_far hm (avg x i)] with j hj hh
    simpa only [d,point_dist x zero_lt_one hi hj,one_mul] using hh
  have hp := hx.pos.trans_le htδ
  obtain ⟨u,hau,hub⟩ := exists_between hab
  let R := u/t
  have hR : 0 < R := div_pos (ha.trans hau) hp
  have he : R*t = u := div_mul_cancel₀ _ hp.ne'
  refine ⟨R,hR, (div_le_div₀ (ha.trans hab).le hub.le hx.pos htδ),?_⟩
  have hi : ∀ᶠ i in U, R * y i ∈ Ioo a b :=
    (ht.const_mul R).eventually (isOpen_Ioo.mem_nhds (by rw [he]; exact ⟨hau,hub⟩))
  filter_upwards [hm,hi] with i hmi hii
  have hj : ∀ᶠ j in U, R * d i j ∈ Ioo a b :=
    ((ty i).const_mul R).eventually (isOpen_Ioo.mem_nhds hii)
  filter_upwards [hm,hj] with j hmj hjj
  simpa only [d,point_dist x zero_lt_one hmi hmj,one_mul,point_dist x hR hmi hmj] using hjj

variable [CompleteSpace E] {f : E → Y} {a b ε r s C : ℝ}

theorem annulus (hn : ¬SequentiallyComplete E) (hc : Control Y C)
    (ha : 0 < a) (hab : a < b) (hε : 0 < ε)
    (hr : ∀ x y, dist x y < ε → dist (f x) (f y) ≤ r)
    (hs : ∀ x y, dist x y ∈ Ioo a b → s ≤ dist (f x) (f y)) :
    s ≤ C*r := by
  by_contra! h
  obtain ⟨x,w,δ,hx⟩ := escaping hn
  have hδ := hx.pos
  have hb := ha.trans hab
  let e := ε/(b/δ)/6
  have he : 0 < e := by unfold e; positivity
  obtain ⟨T,ht⟩ := hx.plan he he
  have hm := ht.mono fun _ hi ↦ hi.1
  obtain ⟨R,hR,hR',hA⟩ := hx.scale hm ha hab
  have hr' : Small f R ε r := fun i j _ _ ↦ hr i j
  obtain ⟨M,hM⟩ := hr'.bounded_image hε
  obtain ⟨D,hd,hD,hf⟩ := hc (f ∘ point x R) M
    (fun i j ↦ hM _ _ (point_norm hx hR i) (point_norm hx hR j))
  have hfar := hf (T.run []) s r h
    (hA.mono fun i hi ↦ hi.mono fun j hj ↦ hs _ _ hj)
  obtain ⟨i,j,hi,hj,hg,hclose⟩ := hx.close he ht hd hfar
  apply (hg.trans_le (hD i j)).not_ge
  apply hr
  rw [point_dist x hR hi hj,mul_comm,← lt_div_iff₀ hR]
  apply lt_of_lt_of_le _ (div_le_div_of_nonneg_left hε.le hR hR')
  unfold e at hclose he
  linarith

theorem sphere (hn : ¬SequentiallyComplete E) (hc : Control Y C)
    (ha : 0 < a) (hε : 0 < ε)
    (hr : ∀ x y, dist x y < ε → dist (f x) (f y) ≤ r)
    (hs : ∀ x y, dist x y = a → s ≤ dist (f x) (f y)) :
    s ≤ (C+1)*r := by
  rw [add_mul,one_mul,add_comm,← sub_le_iff_le_add']
  apply annulus hn hc ha (lt_add_of_pos_right a hε) hε hr
  intro u v huv
  let d := dist u v
  have hd : 0 < d := ha.trans huv.1
  let z := (a/d) • (u-v) + v
  have h₀ : dist z v = a := by
    rw [show z = _ + v from rfl,dist_add_self_left,norm_smul,
      Real.norm_of_nonneg (div_nonneg ha.le hd.le),← dist_eq_norm]
    exact div_mul_cancel₀ _ hd.ne'
  have h₁ : dist z u < ε := by
    have hz : z-u = (a/d-1) • (u-v) := by
      rw [sub_smul,one_smul]
      unfold z
      abel
    rw [dist_eq_norm,hz,norm_smul,Real.norm_eq_abs,abs_of_neg
      (sub_neg.mpr ((div_lt_one hd).mpr huv.1)),← dist_eq_norm]
    change -(a/d-1)*d < ε
    rw [neg_mul,sub_mul,div_mul_cancel₀ _ hd.ne',one_mul]
    linarith [show d < a+ε from huv.2]
  have h₂ := (hs z v h₀).trans (dist_triangle _ (f u) _)
  linarith [hr _ _ h₁]

end WSC
