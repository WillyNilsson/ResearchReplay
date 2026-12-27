import Bidual.Control
import Mathlib.Data.Nat.Pairing

/-!
# Real thresholds

These are the desired final evaluations. Their differences have a direct
upper estimate. We will realize all thresholds on all finite meshes by
one equivalent norm on a space with separable bidual.
-/
noncomputable section
namespace Bidual.Exact

structure Aim where
  m : ℕ
  i : ℕ
  pos : Bool
  n : ℕ

def pre (x : X) (p : Aim) (q : ℝ) :=
  min (window x p.m) (min (tau x (p.n-1)) ((signed p.pos x p.i - q - tau x p.n) / 2))

def raw (x : X) (δ : ℝ) (p : Aim) (q : ℝ) : ℝ := max 0 (pre x p q - δ)

lemma nonneg (x : X) (δ : ℝ) (p : Aim) (q : ℝ) : 0 ≤ raw x δ p q := le_max_left _ _

variable {x y : X} {p : Aim} {q δ γ : ℝ}

lemma seen (h : 0 < raw x δ p q) :
    δ < window x p.m ∧ δ < tau x (p.n-1) ∧ δ < (signed p.pos x p.i - q - tau x p.n) / 2 := by
  have hh := sub_pos.mp ((lt_max_iff.mp h).resolve_left (lt_irrefl _))
  simpa only [pre,lt_min_iff] using hh

lemma sign (hd : 0 ≤ δ) (hq : 0 ≤ q) (h : 0 < raw x δ p q) :
    2 * raw x δ p q ≤ signed p.pos x p.i := by
  have hh : pre x p q ≤ (signed p.pos x p.i - q - tau x p.n) / 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  rw [raw,max_eq_right ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).le]
  linarith [tau_nonneg x p.n]

lemma visible (hd : 0 ≤ δ) (hq : 0 ≤ q) (h : 0 < raw x δ p q) :
    p.i < p.n ∧ q < 4 * radius p.m ∧ 0 < window x p.m := by
  obtain ⟨hl,_,hr⟩ := seen h
  have hb := signed_le p.pos x p.i
  refine ⟨?_,?_,hd.trans_lt hl⟩
  · by_contra! hle
    linarith [le_tau x hle]
  · linarith [tau_nonneg x p.n,site_le x p.i,size_norm x,(window_support (hd.trans_lt hl)).2]

lemma raw_zero (hd : 0 ≤ δ) (hq : 0 ≤ q) (p : Aim) : raw 0 δ p q = 0 := by
  apply le_antisymm _ (nonneg _ _ _ _)
  by_contra! h
  have h1 := sign hd hq h
  have h2 : signed p.pos 0 p.i = 0 := by simp [signed]
  linarith

lemma low (y : X) {p : Aim} {q : ℝ} (h : signed p.pos y p.i ≤ q) :
    raw y 0 p q = 0 := by
  apply le_antisymm _ (nonneg _ _ _ _)
  by_contra! h'
  linarith [(seen h').2.2,tau_nonneg y p.n]

lemma high (x : X) (i : ℕ) (b : Bool) {q : ℝ} (hq : 0 ≤ q) :
    ∃ p : Aim, p.i = i ∧ p.pos = b ∧ signed b x i - q ≤ 3 * raw x 0 p q := by
  let s := (signed b x i - q) / 3
  by_cases hs : 0 < s
  · have hl : s < |x i| := by unfold s at *; linarith [signed_le b x i]
    obtain ⟨k,_,hk,hk'⟩ := cross x hs hl
    obtain ⟨m,hm⟩ := at_scale x
    let p : Aim := ⟨m,i,b,k+1⟩
    refine ⟨p,rfl,rfl,?_⟩
    have hh : s ≤ pre x p q := by
      change s ≤ min (window x m) (min (tau x (k+1-1)) ((signed b x i - q - tau x (k+1)) / 2))
      rw [Nat.add_sub_cancel]
      have hq' : s ≤ ‖x‖ / 2 := by unfold s; linarith [site_le x i,norm_nonneg x,signed_le b x i]
      exact le_min (hq'.trans hm) (le_min hk.le (by unfold s at *; linarith))
    rw [raw,sub_zero]
    have he := hh.trans (le_max_right 0 _)
    unfold s at he
    linarith
  · let p : Aim := ⟨0,i,b,0⟩
    refine ⟨p,rfl,rfl,?_⟩
    unfold s at hs
    linarith [nonneg x 0 p q]

lemma raw_lip (x y : X) (δ γ : ℝ) (p : Aim) (q : ℝ) :
    |raw x δ p q - raw y γ p q| ≤ gap x y δ γ := by
  have hq : |pre x p q - pre y p q| ≤ dist x y := by
    apply abs_min_le (window_lip _ _ _)
    apply abs_min_le (tau_diff _ _ _)
    have h1 := abs_le.mp (signed_lip p.pos x y p.i)
    have h2 := abs_le.mp (tau_diff x y p.n)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  unfold gap
  apply abs_max_le (by rw [sub_self,abs_zero]; positivity)
  have h1 := abs_le.mp hq
  have h2 := abs_le.mp (le_refl |δ-γ|)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma threshold_lip (x : X) (δ : ℝ) (p : Aim) (q r : ℝ) :
    |raw x δ p q - raw x δ p r| ≤ |q-r|/2 := by
  apply abs_max_le (by rw [sub_self,abs_zero]; positivity)
  rw [sub_sub_sub_cancel_right]
  apply abs_min_le (by rw [sub_self,abs_zero]; positivity)
  apply abs_min_le (by rw [sub_self,abs_zero]; positivity)
  have hh := abs_le.mp (le_refl |q-r|)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma raw_pair (x y : X) {p v : Aim} (hi : p.i = v.i) (hs : p.pos ≠ v.pos)
    {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) :
    |(raw x 0 p q - raw y 0 p q) - (raw x 0 v r - raw y 0 v r)| ≤ dist x y := by
  have h1 := abs_le.mp (raw_lip x y 0 0 p q)
  have h2 := abs_le.mp (raw_lip x y 0 0 v r)
  simp only [gap,sub_self,abs_zero,add_zero] at h1 h2
  have aux (x y : X) (hp : 0 < raw x 0 p q) (hv : 0 < raw y 0 v r) :
      2 * (raw x 0 p q + raw y 0 v r) ≤ dist x y := by
    have hl := sign le_rfl hr hv
    rw [flip hs,signed_opp,← hi] at hl
    linarith [sign le_rfl hq hp,(abs_le.mp (signed_lip p.pos x y p.i)).2]
  have hxp := nonneg x 0 p q
  have hyp := nonneg y 0 p q
  have hxv := nonneg x 0 v r
  have hyv := nonneg y 0 v r
  apply abs_le.mpr
  constructor
  · by_cases h : 0 < raw y 0 p q
    · by_cases k : 0 < raw x 0 v r
      · have hb := aux y x h k
        rw [dist_comm y] at hb
        linarith
      · linarith
    · linarith
  · by_cases h : 0 < raw x 0 p q
    · by_cases k : 0 < raw y 0 v r
      · linarith [aux x y h k]
      · linarith
    · linarith

end Bidual.Exact

