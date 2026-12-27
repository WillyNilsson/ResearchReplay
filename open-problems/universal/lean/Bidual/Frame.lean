import Bidual.Windows

/-!
# Measuring one coordinate and two tail radii
-/
noncomputable section
namespace Bidual

def sample (x : X) (p : Label) (k : ℕ) :=
  min (window x p.m) (min (tau x (k-1)) ((signed p.pos x p.i - p.r - tau x k) / 2))

def frame (x : X) (δ : ℝ) : Field := fun q =>
  max 0 (sample x q.1 (time q.1.m q.2) - δ)

lemma frame_nonneg (x : X) (δ : ℝ) (q : Site) : 0 ≤ frame x δ q := le_max_left _ _

lemma sample_window (x : X) (p : Label) (k : ℕ) : sample x p k ≤ window x p.m :=
  min_le_left _ _

lemma sample_before (x : X) (p : Label) (k : ℕ) : sample x p k ≤ tau x (k-1) :=
  (min_le_right _ _).trans (min_le_left _ _)

lemma sample_last (x : X) (p : Label) (k : ℕ) :
    sample x p k ≤ (signed p.pos x p.i - p.r - tau x k) / 2 :=
  (min_le_right _ _).trans (min_le_right _ _)

variable {x y : X} {p : Label} {δ γ : ℝ}

lemma seen {q : Site} (h : 0 < frame x δ q) :
    δ < sample x q.1 (time q.1.m q.2) :=
  sub_pos.mp ((lt_max_iff.mp h).resolve_left (lt_irrefl _))

lemma frame_window (hd : 0 ≤ δ) {q : Site} (h : 0 < frame x δ q) : 0 < window x q.1.m :=
  hd.trans_lt ((seen h).trans_le (sample_window _ _ _))

lemma frame_limit (hd : 0 ≤ δ) {q : Site} (h : 0 < frame x δ q) :
    frame x δ q ≤ (signed q.1.pos x q.1.i - q.1.r - tau x (time q.1.m q.2)) / 2 := by
  rw [frame, max_eq_right (sub_pos.mpr (seen h)).le]
  exact (sub_le_self _ hd).trans (sample_last _ _ _)

lemma frame_sign (hd : 0 ≤ δ) {q : Site} (h : 0 < frame x δ q) :
    2 * frame x δ q ≤ signed q.1.pos x q.1.i := by
  linarith [frame_limit hd h, tau_nonneg x (time q.1.m q.2),
    Nat.cast_nonneg (α := ℝ) q.1.r]

lemma visible (hd : 0 ≤ δ) {q : Site} (h : 0 < frame x δ q) :
    q.1.i < time q.1.m q.2 ∧ q.1.r ≤ delay q.1.m := by
  have he := frame_limit hd h
  have hb := signed_le q.1.pos x q.1.i
  constructor
  · by_contra! hle
    linarith [le_tau x hle, Nat.cast_nonneg (α := ℝ) q.1.r]
  · have hw := (window_support (frame_window hd h)).2
    have hu : (q.1.r:ℝ) ≤ (delay q.1.m:ℝ) := by
      linarith [tau_nonneg x (time q.1.m q.2),site_le x q.1.i, size_norm x, delay_real q.1.m]
    exact_mod_cast hu

lemma frame_valid (x : X) (hd : 0 ≤ δ) : Valid (frame x δ) := by
  intro q hq
  by_contra he
  obtain ⟨hi,hr⟩ := visible hd (lt_of_le_of_ne (frame_nonneg _ _ _) (Ne.symm he))
  have hm := delay_le q.1.m
  unfold time at hi
  exact hq ⟨by omega,by omega,by omega⟩

lemma frame_ends (x : X) (hd : 0 < δ) : ∃ n, Ends (frame x δ) n := by
  obtain ⟨l,hl⟩ := vanishes x hd
  obtain ⟨S,_,hs⟩ := few_windows x
  refine ⟨l + S.sup delay,?_⟩
  intro q hq
  by_contra he
  have hu := lt_of_le_of_ne (frame_nonneg _ _ _) (Ne.symm he)
  have hm := hs _ (frame_window hd.le hu)
  have hle : delay q.1.m ≤ S.sup delay := Finset.le_sup (f := delay) hm
  have ht := (seen hu).trans_le (sample_before _ _ _)
  have hl' : l ≤ time q.1.m q.2 - 1 := by unfold time; omega
  exact (not_le.mpr ht) (tau_le fun i hi => (hl i (hl'.trans hi)).le)

lemma sample_lip (x y : X) (p : Label) (k : ℕ) :
    |sample x p k - sample y p k| ≤ dist x y := by
  apply abs_min_le (window_lip _ _ _)
  apply abs_min_le (tau_diff _ _ _)
  have h1 := abs_le.mp (signed_lip p.pos x y p.i)
  have h2 := abs_le.mp (tau_diff x y k)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma frame_lip (x y : X) (δ γ : ℝ) (q : Site) :
    |frame x δ q - frame y γ q| ≤ dist x y + |δ-γ| := by
  apply abs_max_le (by rw [sub_self,abs_zero]; positivity)
  have h1 := abs_le.mp (sample_lip x y q.1 (time q.1.m q.2))
  have h2 := abs_le.mp (le_refl |δ-γ|)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma flip {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

lemma pair_lip (x y : X) (hd : 0 ≤ δ) (hg : 0 ≤ γ) (p q : Site)
    (hi : p.1.i = q.1.i) (hs : p.1.pos ≠ q.1.pos) :
    |(frame x δ p - frame y γ p) - (frame x δ q - frame y γ q)| ≤ dist x y + |δ-γ| := by
  have h1 := abs_le.mp (frame_lip x y δ γ p)
  have h2 := abs_le.mp (frame_lip x y δ γ q)
  have aux (x y : X) (δ γ : ℝ) (hd : 0 ≤ δ) (hg : 0 ≤ γ)
      (hp : 0 < frame x δ p) (hq : 0 < frame y γ q) :
      2 * (frame x δ p + frame y γ q) ≤ dist x y := by
    have hl := frame_sign hg hq
    rw [flip hs,signed_opp,← hi] at hl
    linarith [frame_sign hd hp,(abs_le.mp (signed_lip p.1.pos x y p.1.i)).2]
  have h0 := abs_nonneg (δ-γ)
  have hxp := frame_nonneg x δ p
  have hyp := frame_nonneg y γ p
  have hxq := frame_nonneg x δ q
  have hyq := frame_nonneg y γ q
  apply abs_le.mpr
  constructor
  · by_cases h : 0 < frame y γ p
    · by_cases k : 0 < frame x δ q
      · have hb := aux y x γ δ hg hd h k
        rw [dist_comm y] at hb
        linarith
      · linarith
    · linarith
  · by_cases h : 0 < frame x δ p
    · by_cases k : 0 < frame y γ q
      · linarith [aux x y δ γ hd hg h k]
      · linarith
    · linarith

end Bidual

