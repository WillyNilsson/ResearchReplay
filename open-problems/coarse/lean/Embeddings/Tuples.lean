import Embeddings.Base

/-!
# Increasing tuples and their interlacing

Read a list as a tuple, with newest element first. The tuples need not be
increasing everywhere. Each coordinate law can enforce an arbitrary lower
cutoff determined by earlier entries. We only need one consequence of order
to obtain separation, namely that a prescribed initial count is attained.
-/
noncomputable section
open Filter Topology
namespace Coarse

abbrev Seq := List ℕ

def U : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)

lemma U_tail (b : ℕ) : ∀ᶠ i in U, b < i :=
  (eventually_gt_atTop b).filter_mono (Ultrafilter.of_le _)

def run : ℕ → Seq → Ultrafilter Seq
| 0, x => pure x
| n+1, x => U >>= fun i => run n (i :: x)

lemma stop {x : Seq} {P : Seq → Prop} :
    (∀ᶠ z in run 0 x, P z) ↔ P x := Iff.rfl

lemma step {x : Seq} {n : ℕ} {P : Seq → Prop} :
    (∀ᶠ z in run (n+1) x, P z) ↔ ∀ᶠ i in U, ∀ᶠ z in run n (i :: x), P z :=
  Iff.rfl

def count : Seq → ℕ → ℕ
| [], _ => 0
| j::x, i => if j < i then count x i + 1 else count x i

lemma count_le (x : Seq) (i : ℕ) : count x i ≤ x.length := by
  induction x with
  | nil => exact le_rfl
  | cons j x ih =>
    rw [count, List.length_cons]
    split <;> omega

lemma count_end (x : Seq) : ∀ᶠ i in (atTop : Filter ℕ), count x i = x.length := by
  induction x with
  | nil => exact Eventually.of_forall fun _ => rfl
  | cons j x ih =>
    filter_upwards [ih, eventually_gt_atTop j] with i h hi
    rw [count, if_pos hi, h, List.length_cons]

lemma run_len (n : ℕ) (x : Seq) :
    ∀ᶠ z : Seq in run n x, z.length = x.length + n := by
  induction n generalizing x with
  | zero => exact stop.mpr rfl
  | succ n ih =>
    rw [step]
    exact Eventually.of_forall fun i => (ih (i::x)).mono fun z hz => by
      rw [hz, List.length_cons]
      omega

lemma run_count (n : ℕ) (x : Seq) (i : ℕ) :
    ∀ᶠ z in run n x, count z i = count x i := by
  induction n generalizing x with
  | zero => exact stop.mpr rfl
  | succ n ih =>
    rw [step]
    filter_upwards [U_tail i] with j hj
    exact (ih (j::x)).mono fun z hz => by rw [hz, count, if_neg (by omega)]

lemma run_attains (n : ℕ) (x : Seq) (a : ℕ) (ha : a ≤ n) :
    ∀ᶠ z in run n x, ∃ i, count z i = x.length + a := by
  induction a generalizing n x with
  | zero =>
    obtain ⟨i,hi⟩ := (count_end x).exists
    exact (run_count n x i).mono fun _ hz => ⟨i, hz.trans hi⟩
  | succ a ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [step]
      exact Eventually.of_forall fun j => (ih n (j::x) (by omega)).mono fun z hz => by
        obtain ⟨i,hi⟩ := hz
        exact ⟨i, by rw [hi, List.length_cons]; omega⟩

def spread (x y : Seq) (k l : ℕ) (τ : ℝ) : Prop :=
  ∀ i, |(count x i : ℝ) / k - (count y i : ℝ) / l| ≤ τ

lemma spread.symm {x y : Seq} {k l : ℕ} {τ : ℝ}
    (h : spread x y k l τ) : spread y x l k τ := by
  intro i
  rw [abs_sub_comm]
  exact h i

lemma advance {x y : Seq} {k l : ℕ} {τ : ℝ}
    (h : spread x y k l τ)
    (hs : 1 / (k : ℝ) ≤ τ)
    (hs' : (x.length : ℝ) / k ≤ (y.length : ℝ) / l) :
    ∀ᶠ j in U, spread (j::x) y k l τ := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 ((count_end x).and (count_end y))
  filter_upwards [U_tail m] with j hj
  intro i
  have hh := h i
  rw [count]
  split
  · rename_i hji
    obtain ⟨hx,hy⟩ := hm i (hj.trans hji).le
    rw [hx, hy] at hh
    rw [hx, hy, Nat.cast_add, Nat.cast_one, add_div]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hh).1, show 0 ≤ 1 / (k : ℝ) by positivity],
      by linarith⟩
  · exact hh

variable {I : Type*} {f : Seq → One I} {M ε τ : ℝ} {k l : ℕ}

lemma choose_left (x y : Seq) (n m : ℕ)
    (h : spread x y k l τ) (hs : 1 / (k : ℝ) ≤ τ)
    (hs' : (x.length : ℝ) / k ≤ (y.length : ℝ) / l)
    (hf : Far f ε (run (n+1) x) (run m y)) :
    ∃ j, spread (j::x) y k l τ ∧ Far f ε (run n (j::x)) (run m y) := by
  obtain ⟨r, hr, hfar⟩ := hf
  obtain ⟨j, hj, hj'⟩ := ((advance h hs hs').and (step.mp hfar)).exists
  exact ⟨j, hj, r, hr, hj'⟩

lemma ratio_le (x : Seq) (n k : ℕ) (hk : k > 0) (hx : x.length + n = k) :
    (x.length : ℝ) / k ≤ 1 := by
  rw [div_le_one (by exact_mod_cast hk : (0 : ℝ) < k)]
  exact_mod_cast show x.length ≤ k by omega

lemma ratio_eq (x : Seq) (k : ℕ) (hk : k > 0) (hx : x.length + 0 = k) :
    (x.length : ℝ) / k = 1 := by
  simp only [Nat.add_zero] at hx
  rw [hx, div_self (by positivity)]

lemma expose (hb : ∀ i, ‖f i‖ ≤ M)
    (hk : k > 0) (hl : l > 0)
    (hs : 1 / (k : ℝ) ≤ τ) (ht : 1 / (l : ℝ) ≤ τ)
    (n m : ℕ) (x y : Seq)
    (hx : x.length + n = k) (hy : y.length + m = l)
    (h : spread x y k l τ) (hf : Far f ε (run n x) (run m y)) :
    ∃ u v : Seq, u.length = k ∧ v.length = l ∧
        spread u v k l τ ∧ ε < ‖f u - f v‖ := by
  by_cases hn : n = 0 ∧ m = 0
  · obtain ⟨rfl, rfl⟩ := hn
    obtain ⟨r, hr, hfar⟩ := hf
    exact ⟨x, y, hx, hy, h, hr.trans_le (stop.mp (stop.mp hfar))⟩
  by_cases hL : n > 0 ∧ (x.length : ℝ) / k ≤ (y.length : ℝ) / l
  · obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.1.ne'
    obtain ⟨j, hj, hj'⟩ := choose_left x y n' m h hs hL.2 hf
    exact expose hb hk hl hs ht n' m (j::x) y
      (by rw [List.length_cons]; omega) hy hj hj'
  · have hR : m > 0 ∧ (y.length : ℝ) / l ≤ (x.length : ℝ) / k := by
      by_cases hn' : n = 0
      · subst n
        exact ⟨by omega, (ratio_le y m l hl hy).trans (ratio_eq x k hk hx).ge⟩
      have hlt : (y.length : ℝ) / l < (x.length : ℝ) / k :=
        lt_of_not_ge fun hg => hL ⟨by omega, hg⟩
      refine ⟨?_, hlt.le⟩
      by_contra! hm
      obtain rfl : m = 0 := by omega
      exact hlt.not_ge ((ratio_le x n k hk hx).trans (ratio_eq y l hl hy).ge)
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hR.1.ne'
    obtain ⟨j, hj, hj'⟩ :=
      choose_left y x m' n h.symm ht hR.2 (one_far_swap hb hf)
    exact expose hb hk hl hs ht n m' x (j::y)
      hx (by rw [List.length_cons]; omega) hj.symm (one_far_swap hb hj')
termination_by n + m
decreasing_by all_goals omega

end Coarse
