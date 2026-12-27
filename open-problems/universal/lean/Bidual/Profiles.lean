import Bidual.Source

/-!
# The two heights in the lower-bound test
-/
noncomputable section
open Filter Topology
namespace Bidual.Obstruction

abbrev Signs := ℕ → Bool
def signedValue (a : Bool) (x : ℝ) : ℝ := if a then x else -x

def profile (A : Signs) (r s : ℝ) (i n : ℕ) : X where
  toFun := fun j => signedValue (A j) (if j ≤ i then r else if j ≤ n then s else 0)
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite,Nat.cofinite_eq_atTop]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (max i n)] with j hj
    have h1 : ¬ j ≤ i := by omega
    have h2 : ¬ j ≤ n := by omega
    simp [h1,h2,signedValue]

def middle (A : Signs) (s : ℝ) (m : ℕ) := profile A (2*s) 0 m m
def outer (A : Signs) (s a : ℝ) (i n : ℕ) := profile A (2*s+a) s i n

lemma middle_bound (A : Signs) {s : ℝ} (hs : 0 ≤ s) (m : ℕ) :
    dist (middle A s m) 0 ≤ 2*s := by
  apply Bidual.dist_le (by positivity)
  intro j
  change |signedValue (A j) (if j ≤ m then 2*s else if j ≤ m then (0:ℝ) else 0) - 0| ≤ _
  simp only [signedValue,ite_self,sub_zero]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma outer_near (A : Signs) {s a : ℝ} (hs : 0 ≤ s) (ha : s ≤ a)
    {i m n : ℕ} (hi : i ≤ m) (hm : m ≤ n) :
    dist (outer A s a i n) (middle A s m) ≤ a := by
  apply Bidual.dist_le (hs.trans ha)
  intro j
  change |signedValue (A j) (if j ≤ i then 2*s+a else if j ≤ n then s else 0) -
    signedValue (A j) (if j ≤ m then 2*s else if j ≤ m then (0:ℝ) else 0)| ≤ a
  simp only [signedValue,ite_self]
  split_ifs <;> first | omega | (apply abs_le.mpr; constructor <;> linarith)

lemma outer_far {A B : Signs} {i : ℕ} (h : A i ≠ B i) {s a : ℝ}
    (hs : 0 ≤ s) (ha : s ≤ a) (n : ℕ) :
    dist (outer A s a i n) (outer B s s i n) = a + 5*s := by
  apply le_antisymm
  · apply Bidual.dist_le (by linarith)
    intro j
    change |signedValue (A j) (if j ≤ i then 2*s+a else if j ≤ n then s else 0) -
      signedValue (B j) (if j ≤ i then 2*s+s else if j ≤ n then s else 0)| ≤ _
    simp only [signedValue]
    split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith
  · apply le_trans _ (site_dist _ _ i)
    change a + 5*s ≤ |signedValue (A i) (if i ≤ i then 2*s+a else if i ≤ n then s else 0) -
      signedValue (B i) (if i ≤ i then 2*s+s else if i ≤ n then s else 0)|
    simp only [le_refl,if_true,signedValue]
    cases h1 : A i <;> cases h2 : B i <;> simp [h1,h2] at h
    · exact le_trans (by linarith : a + 5*s ≤ -(-(2*s+a) - (2*s+s))) (neg_le_abs _)
    · exact le_trans (by linarith : a + 5*s ≤ 2*s+a - -(2*s+s)) (le_abs_self _)

end Bidual.Obstruction

