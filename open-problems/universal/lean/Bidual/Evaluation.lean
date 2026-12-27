import Bidual.Space

/-!
# Bidual evaluations

Each test is a finite linear combination of coordinates. The same
inequalities therefore hold in the bidual by evaluating those combinations.
-/
noncomputable section
open Finset
namespace Bidual

def probe : Test → Dual
  | .point p => coord p
  | .pair p q _ _ => coord p - coord q
  | .pool S _ c _ => (64:ℝ)⁻¹ • ∑ e ∈ S, c e •
       (e.wt • (coord (e.p,e.b) - coord (e.p,e.a)))

lemma probe_apply (a : Test) (z : H) : probe a z = read (vals z) a := by
  cases a with
  | point => rfl
  | pair => rfl
  | pool S h c hc =>
    simp only [probe,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.sub_apply,smul_eq_mul,read,Jump.diff,vals,div_eq_inv_mul]

lemma probe_norm (a : Test) : ‖probe a‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  rw [Real.norm_eq_abs,probe_apply,one_mul]
  exact read_le z a

def arr (w : Second) : Field := fun p => w (coord p)

@[simp] lemma arr_sub (w v : Second) : arr (w-v) = arr w - arr v := rfl
@[simp] lemma arr_zero : arr 0 = 0 := rfl

lemma arr_valid (w : Second) : Valid (arr w) := by
  intro p h
  have he : coord p = 0 := by
    ext z
    exact vals_valid z p h
  simp [arr,he]

lemma arr_read (w : Second) (a : Test) : w (probe a) = read (arr w) a := by
  cases a with
  | point => rfl
  | pair => exact map_sub w _ _
  | pool S h c hc =>
    simp only [probe,map_smul,map_sum,map_sub,smul_eq_mul,read,Jump.diff,arr,div_eq_inv_mul]

lemma arr_bound (w : Second) : Bound (arr w) ((64 * ‖w‖)^2) := by
  apply bound_of_read
  intro a
  rw [← arr_read,← Real.norm_eq_abs]
  exact (w.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (probe_norm a))

def labels (n : ℕ) : Finset Label :=
  ((range n) ×ˢ ((range n) ×ˢ ((range n) ×ˢ (univ : Finset Bool)))).image
    (fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩)

def sites (n : ℕ) : Finset Site := labels n ×ˢ range (n+1)

lemma mem_sites {p : Site} (h : Live p) {n : ℕ} (ht : p.2 ≤ n) : p ∈ sites n := by
  refine mem_product.mpr ⟨mem_image.mpr ⟨(p.1.m,p.1.i,p.1.r,p.1.pos),?_,rfl⟩,mem_range.mpr ?_⟩
  · exact mem_product.mpr ⟨mem_range.mpr (h.1.trans_le ht),
      mem_product.mpr ⟨mem_range.mpr (h.2.1.trans_le ht),
      mem_product.mpr ⟨mem_range.mpr (h.2.2.trans_le ht),mem_univ _⟩⟩⟩
  · omega

def atom (p : Site) : H := by
  classical
  exact if h : Live p then pack (spike_valid h) (spike_bound p) (spike_ends p) else 0

def project (n : ℕ) (x : Field) : H := ∑ p ∈ sites n, x p • atom p

lemma project_vals {x : Field} (hx : Valid x) (n : ℕ) : vals (project n x) = cut n x := by
  classical
  funext p
  simp only [vals,project,map_sum,map_smul,smul_eq_mul]
  have ha (q : Site) : x q * coord p (atom q) = if p = q then x q else 0 := by
    unfold atom
    split
    · change x q * spike q p = _
      simp [spike]
    · next h => simp [hx q h]
  simp only [ha,sum_ite_eq,cut]
  by_cases hn : p.2 ≤ n
  · by_cases hp : Live p
    · simp [hn,mem_sites hp hn]
    · simp [hx p hp]
  · have hh : p ∉ sites n := fun h => hn (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp h).2))
    simp [hn,hh]

lemma project_norm {x : Field} {u : ℝ} (hv : Valid x) (hb : Bound x u) (n : ℕ) :
    ‖project n x‖ ^ 2 ≤ 8*u := by
  have h : Bound (vals (project n x)) (2*u) := by rw [project_vals hv]; exact hb.cut hv n
  exact (norm_bound_sq h).trans (by linarith)

lemma project_le (z : H) (n : ℕ) : ‖project n (vals z)‖ ≤ 256 * ‖z‖ := by
  have hs := project_norm (vals_valid z) (vals_bound z) n
  apply le_of_abs_le
  apply abs_le_of_sq_le_sq _ (by positivity)
  nlinarith [sq_nonneg ‖z‖]

def approx (n : ℕ) (f : Dual) : Dual := ∑ p ∈ sites n, f (atom p) • coord p

lemma approx_apply (n : ℕ) (f : Dual) (z : H) : approx n f z = f (project n (vals z)) := by
  simp only [approx,project,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    map_sum,map_smul,vals,smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma approx_second (n : ℕ) (f : Dual) (w : Second) : w (approx n f) = f (project n (arr w)) := by
  simp only [approx,project,map_sum,map_smul,arr,smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

end Bidual

