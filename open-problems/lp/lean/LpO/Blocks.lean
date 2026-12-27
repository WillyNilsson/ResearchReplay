import LpO.Labels
import LpO.Collapse

/-!
# A radius estimate with interleaved colors
Eliminate the last label first. Every time a label of color t is
eliminated, its lost energy is added to the account of t.
-/
noncomputable section
open Set Filter Topology Finset
open scoped ENNReal
namespace LpO

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : Type*}
variable {d D : ℕ} {F : Labels → Seq p} {A : Labels → T → ℝ}
variable {col : ℕ → T} {M C ε : ℝ}

def Same (d : ℕ) (col : ℕ → T) (t : T) (u v : Labels) : Prop :=
  ∀ j, j < d → col j ≠ t → u j = v j

structure Account (col : ℕ → T) (d : ℕ) (F : Labels → Seq p)
    (A : Labels → T → ℝ) (M C : ℝ) : Prop where
  bounded : ∀ u, ‖F u‖ ≤ M
  first : Before d F
  prior : Before d A
  nonneg : ∀ u t, 0 ≤ A u t
  pay : ∀ u v t, Same d col t u v → en (F u) (F v) + A u t + A v t ≤ C

theorem Account.upper (h : Account col d F A M C) (u : Labels) (t : T) :
    A u t ≤ C := by
  have hh := h.pay u u t (fun _ _ _ ↦ rfl)
  linarith [en_nn (F u) (F u),h.nonneg u t]

variable [DecidableEq T]

def slice {Y : Type*} (d : ℕ) (G : Labels → Y) (u : Labels) (i : ℕ) :=
  G (put u d i)

def next (col : ℕ → T) (d : ℕ) (F : Labels → Seq p) (A : Labels → T → ℝ)
    (u : Labels) (t : T) :=
  ul (fun i ↦ slice d A u i t) + if col d = t then loss (slice d F u) else 0

theorem Before.slice_eq {Y : Type*} {G : Labels → Y} (hg : Before (d+1) G)
    {u v : Labels} (h : ∀ j, j < d → u j = v j) : slice d G u = slice d G v := by
  funext i
  apply hg
  intro j hj
  by_cases hh : j = d
  · subst j; simp [put]
  · simp [put,hh,h j (by omega)]

omit [DecidableEq T] in
theorem Account.lim (h : Account col (d+1) F A M C) (u : Labels) (t : T) :
    Tendsto (fun i ↦ slice d A u i t) U (𝓝 (ul (fun i ↦ slice d A u i t))) :=
  (ul_spec (a := 0) (b := C) fun _ ↦ ⟨h.nonneg _ t,h.upper _ t⟩).2

theorem Account.step (h : Account col (d+1) F A M C) (hp : 0 < p.toReal) :
    Account col d (fun u ↦ center (slice d F u)) (next col d F A) M C := by
  have hf (u : Labels) (i : ℕ) : ‖slice d F u i‖ ≤ M := h.bounded _
  constructor
  · exact fun u ↦ (center_spec (hf u)).1
  · intro u v huv
    exact congrArg center (h.first.slice_eq huv)
  · intro u v huv
    unfold next
    rw [h.first.slice_eq huv,h.prior.slice_eq huv]
  · intro u t
    unfold next
    apply add_nonneg
    · exact ge_of_tendsto (h.lim u t) (Eventually.of_forall fun _ ↦ h.nonneg _ t)
    · split
      · exact loss_nonneg (hf u)
      · exact le_rfl
  · intro u v t huv
    by_cases he : col d = t
    · simp only [next,if_pos he]
      apply independent hp (hf u) (hf v) (h.lim u t) (h.lim v t)
      intro i j
      apply h.pay
      intro b hb hne
      have hh : b ≠ d := by rintro rfl; contradiction
      simp [put,hh,huv b (by omega) hne]
    · simp only [next,if_neg he,add_zero]
      apply shared hp (hf u) (hf v) (h.lim u t) (h.lim v t)
      intro i
      apply h.pay
      intro b hb hne
      by_cases hh : b = d
      · subst b; simp [put]
      · simp [put,hh,huv b (by omega) hne]

variable [Fintype T]

theorem Account.lift (h : Account col (d+1) F A M C) (hp : 0 < p.toReal)
    (u : Labels) (z : Seq p) :
    Tendsto (fun i ↦ en (F (put u d i)) z + ∑ t, A (put u d i) t) U
      (𝓝 (en (center (slice d F u)) z + ∑ t, next col d F A u t)) := by
  have hf (i : ℕ) : ‖slice d F u i‖ ≤ M := h.bounded _
  have ht := (split hp hf z).add
    (tendsto_finset_sum univ (fun t _ ↦ h.lim u t))
  simp only [next,sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [← add_assoc,add_right_comm]
  exact ht

theorem Account.concentrate (hp : 0 < p.toReal) (h : Account col d F A M C)
    (he : 0 < ε) : ∃ z, Many d fun u ↦
    en (F u) z + ∑ t, A u t < Fintype.card T * C + ε := by
  induction d generalizing F A with
  | zero =>
    let u : Labels := fun _ ↦ 0
    refine ⟨F u,?_⟩
    change en (F u) (F u) + ∑ t, A u t < _
    rw [en,sub_self,norm_zero,Real.zero_rpow hp.ne',zero_add]
    apply lt_of_le_of_lt (sum_le_sum (s := univ) (fun t _ ↦ h.upper u t))
    simpa using lt_add_of_pos_right (Fintype.card T * C) he
  | succ d ih =>
    obtain ⟨z,hz⟩ := ih (h.step hp)
    refine ⟨z,?_⟩
    rw [Many]
    exact hz.mono fun u hu ↦ (h.lift hp u z).eventually_lt_const hu

omit [DecidableEq T] in
theorem blocks (hp : 0 < p.toReal)
    (hb : ∀ u, ‖F u‖ ≤ M) (hf : Before d F)
    (hc : ∀ u v t, Same d col t u v → en (F u) (F v) ≤ C)
    (he : 0 < ε) {I : Type*} [Fintype I] (slots : I → ℕ → ℕ)
    (hs : ∀ x, Slots d D (slots x)) :
    ∃ (z : Seq p) (u : Labels), (∀ i j, i < j → j < D → u i < u j) ∧
        ∀ x, en (F (u ∘ slots x)) z ≤ Fintype.card T * C + ε := by
  classical
  have h : Account col d F (fun _ _ ↦ 0) M C :=
    ⟨hb,hf,fun _ _ _ ↦ rfl,fun _ _ ↦ le_rfl,fun u v t h' ↦ by
      simpa only [add_zero] using hc u v t h'⟩
  obtain ⟨z,hz⟩ := h.concentrate hp he
  let P := fun u ↦ en (F u) z ≤ Fintype.card T * C + ε
  have hm : Many d P := hz.mono fun u hu ↦ by simpa [P] using hu.le
  have hP : Before d P := fun u v huv ↦ by simp only [P,hf u v huv]
  have hw := Many.every (d := D) (fun u x ↦ P (u ∘ slots x))
    (fun x ↦ hm.slots _ (hs x) hP)
  obtain ⟨u,hu,hx⟩ := ((Many.increasing D).and hw).witness
  exact ⟨z,u,hu,hx⟩

end LpO
