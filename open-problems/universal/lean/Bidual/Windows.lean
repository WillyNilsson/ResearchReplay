import Bidual.Source

/-!
# Windows of radii and observation times
-/
noncomputable section
namespace Bidual

def size (x : X) := max 1 ‖x‖

lemma size_norm (x : X) : ‖x‖ ≤ size x := le_max_right _ _

lemma size_ge (x : X) : 1 ≤ size x := le_max_left _ _

def window (x : X) (m : ℕ) : ℝ :=
  max 0 (min (size x - radius m / 2) (4 * radius m - size x))

lemma window_nonneg (x : X) (m : ℕ) : 0 ≤ window x m := le_max_left _ _

lemma window_lip (x y : X) (m : ℕ) :
    |window x m - window y m| ≤ dist x y := by
  have hd : |size x - size y| ≤ dist x y := by
    apply abs_max_le (by simp)
    rw [dist_eq_norm]
    exact abs_norm_sub_norm_le _ _
  apply abs_max_le (by simp)
  apply abs_min_le
  · rw [sub_sub_sub_cancel_right]
    exact hd
  · rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact hd

lemma window_support {x : X} {m : ℕ} (h : 0 < window x m) :
    radius m / 2 < size x ∧ size x < 4 * radius m := by
  obtain ⟨hl,hr⟩ := lt_min_iff.mp ((lt_max_iff.mp h).resolve_left (lt_irrefl _))
  exact ⟨by linarith,by linarith⟩

lemma at_scale (x : X) : ∃ m : ℕ, ‖x‖ / 2 ≤ window x m := by
  obtain ⟨m,hl,hr⟩ := exists_nat_pow_near (size_ge x) (show (1:ℝ) < 2 by norm_num)
  rw [pow_succ] at hr
  refine ⟨m, le_trans ?_ (le_max_right _ _)⟩
  unfold radius
  have := size_norm x
  exact le_min (by linarith) (by linarith)

lemma few_windows (x : X) :
    ∃ S : Finset ℕ, S.card ≤ 3 ∧ ∀ m, 0 < window x m → m ∈ S := by
    obtain ⟨l,h1,h2⟩ := exists_nat_pow_near (size_ge x) (show (1:ℝ) < 2 by norm_num)
    refine ⟨Finset.Icc (l-1) (l+1),by rw [Nat.card_Icc]; omega,?_⟩
    intro m h
    obtain ⟨h3,h4⟩ := window_support h
    have hu : m < l + 2 := by
      by_contra! hle
      have hh := radius_mono hle
      change radius m / 2 < size x at h3
      unfold radius at *
      rw [show l+2 = (l+1)+1 by omega, pow_succ _ (l+1)] at hh
      linarith
    have hl : l < m + 2 := by
      by_contra! hle
      have hh := radius_mono hle
      unfold radius at *
      rw [pow_add] at hh
      linarith
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩

def delay (m : ℕ) := m + 4 * 2^m
def time (m t : ℕ) := t - delay m

lemma delay_le (m : ℕ) : m ≤ delay m := Nat.le_add_right _ _

lemma delay_real (m : ℕ) : 4 * radius m ≤ (delay m : ℝ) := by
  unfold delay radius
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) m]

lemma time_mono (m : ℕ) : Monotone (time m) := fun _ _ h => Nat.sub_le_sub_right h _

lemma time_zero (m : ℕ) : time m 0 = 0 := Nat.zero_sub _

lemma time_at (m n : ℕ) : time m (n + delay m) = n := Nat.add_sub_cancel _ _

def signed (b : Bool) (x : X) (i : ℕ) : ℝ := if b then x i else -x i

lemma signed_le (b : Bool) (x : X) (i : ℕ) : signed b x i ≤ |x i| := by
  unfold signed
  split
  · exact le_abs_self _
  · exact neg_le_abs _

lemma signed_opp (b : Bool) (x : X) (i : ℕ) : signed (!b) x i = -signed b x i := by
  cases b <;> simp [signed]

lemma signed_lip (b : Bool) (x y : X) (i : ℕ) :
    |signed b x i - signed b y i| ≤ dist x y := by
  have h := site_dist x y i
  cases b
  · simp only [signed,Bool.false_eq_true,if_false,neg_sub_neg,abs_sub_comm (y i)]
    exact h
  · exact h

end Bidual

