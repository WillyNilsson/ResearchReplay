import Bidual.Energy
import Bidual.Recover

/-!
# Separability of the continuous bidual

An approximation stores two natural numbers and a finite rounded array.
The reconstruction is allowed to be any element with the same data.
-/
noncomputable section
open TopologicalSpace
namespace Bidual

abbrev Code := Σ k : ℕ × ℕ, (↥(sites k.2) → ℤ)

def Fits (u : ℝ) (d : Code) (w : Second) : Prop :=
  let M := d.1.1
  let T := d.1.2
  M ≤ T ∧ Tail (arr w) M (u / 4) ∧ Tail (arr w) T (u / radius M ^ 2 / 4) ∧
    ∀ p : ↥(sites T), ⌊arr w p / Real.sqrt (u / margin M T)⌋ = d.2 p

lemma has_code {u : ℝ} (hu : 0 < u) (w : Second) : ∃ d : Code, Fits u d w := by
  obtain ⟨M,hM⟩ := (arr_bound w).tail (show 0 < u / 4 by positivity)
  have hr := radius_pos M
  obtain ⟨t,ht⟩ := (arr_bound w).tail (show 0 < u / radius M ^ 2 / 4 by positivity)
  let T := max M t
  exact ⟨⟨(M,T),fun p => ⌊arr w p / Real.sqrt (u / margin M T)⌋⟩,
    le_max_left _ _,hM,ht.mono (le_max_right _ _),fun _ => rfl⟩

lemma floor_cell {x y r : ℝ} (hr : 0 < r)
    (h : ⌊x / Real.sqrt r⌋ = ⌊y / Real.sqrt r⌋) : (x-y)^2 ≤ r := by
  have hp := Real.sqrt_pos.mpr hr
  have h1 := Int.floor_le (x / Real.sqrt r)
  have h2 := Int.floor_le (y / Real.sqrt r)
  have h3 := Int.lt_floor_add_one (x / Real.sqrt r)
  have h4 := Int.lt_floor_add_one (y / Real.sqrt r)
  rw [h] at h1 h3
  have ha : x / Real.sqrt r - y / Real.sqrt r < 1 := by linarith
  have hb : y / Real.sqrt r - x / Real.sqrt r < 1 := by linarith
  rw [← sub_div,div_lt_iff₀ hp] at ha hb
  have hu := sq_lt_sq' (show -Real.sqrt r < x-y by linarith)
    (show x-y < Real.sqrt r by linarith)
  rw [Real.sq_sqrt hr.le] at hu
  exact hu.le

lemma close_code {w v : Second} {u : ℝ} (hu : 0 < u) {d : Code}
    (hw : Fits u d w) (hv : Fits u d v) : ‖w-v‖^2 ≤ 88*u := by
  rcases d with ⟨⟨M,T⟩,d⟩
  obtain ⟨hMT,hm,ht,hp⟩ := hw
  obtain ⟨_,hm',ht',hp'⟩ := hv
  have h1 : Tail (arr w - arr v) M u := by
    convert hm.sub hm' using 1
    ring
  have h2 : Tail (arr w - arr v) T (u/radius M ^ 2) := by
    convert ht.sub ht' using 1
    ring
  have hb : Bound (arr (w-v)) (11*u) := by
    rw [arr_sub]
    apply finite_control h1 h2 hMT hu.le
    intro p he
    rw [Pi.sub_apply]
    have hpos := div_pos hu (margin_pos M T)
    by_cases h : Live p
    · let q : ↥(sites T) := ⟨p,mem_sites h he⟩
      exact floor_cell hpos ((hp q).trans (hp' q).symm)
    · rw [arr_valid w _ h,arr_valid v _ h,sub_zero]
      simpa using hpos.le
  exact (recover_sq hb).trans (by linarith)

def center (u : ℝ) (d : Code) : Second := by
  classical
  exact if h : ∃ w, Fits u d w then h.choose else 0

lemma near_center {ε : ℝ} (hε : 0 < ε) (w : Second) :
    ∃ d : Code, dist w (center (ε ^ 2 / 100) d) < ε := by
  have hu : 0 < ε ^ 2 / 100 := by positivity
  obtain ⟨d,hd⟩ := has_code hu w
  have hc : Fits (ε ^ 2 / 100) d (center (ε ^ 2 / 100) d) := by
    unfold center
    split
    · next h => exact h.choose_spec
    · next h => exact (h ⟨w,hd⟩).elim
  refine ⟨d,?_⟩
  rw [dist_eq_norm w (center (ε ^ 2 / 100) d)]
  nlinarith [close_code hu hd hc]

theorem bidual_separable : SeparableSpace (StrongDual ℝ (StrongDual ℝ H)) := by
  let f (n : ℕ) := center ((1 / ((n:ℝ)+1)) ^ 2 / 100)
  refine ⟨⟨⋃ n, Set.range (f n), Set.countable_iUnion (fun _ => Set.countable_range _),?_⟩⟩
  intro w
  refine (Metric.mem_closure_iff (a := (w : Second)) (s := ⋃ n, Set.range (f n))).mpr ?_
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨d,hd⟩ := near_center (by positivity : 0 < 1 / ((n:ℝ)+1)) w
  exact ⟨f n d,Set.mem_iUnion.mpr ⟨n,Set.mem_range_self _⟩,hd.trans hn⟩

end Bidual

