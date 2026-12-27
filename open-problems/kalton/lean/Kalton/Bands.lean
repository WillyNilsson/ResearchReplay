import Kalton.FiniteProjection

/-!
# A separating family of finite rank projections

The family is not required to have bounded partial sums. The last condition
says that a functional annihilating the blocks in the support of a vector
also annihilates the vector. Here we construct the family in the separable
case. The transfinite step is in a later file.
-/
noncomputable section
open Set Filter Topology Metric TopologicalSpace

namespace Kalton

universe u

structure Bands (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : Type u
  p : I → E →L[ℝ] E
  small : ∀ i, FiniteDimensional ℝ (imL (p i))
  proj : ∀ i x, p i (p i x) = p i x
  orth : ∀ i j, i ≠ j → ∀ x, p i (p j x) = 0
  strong : ∀ (x : E) (g : StrongDual ℝ E),
    (∀ i, p i x = 0 ∨ ∀ y, g (p i y) = 0) → g x = 0

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace SmallProj

/-- Order projections so that the range at step n+1 contains small lifts
of the values at step n. -/
structure Ladder (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  P : ℕ → SmallProj E
  zero : ∀ x, (P 0).op x = 0
  mono : Monotone P
  lift : ∀ n, Lifts (P n) (P (n+1))
  approx : ∀ (x : E) (ε : ℝ), 0 < ε → ∃ n z, (P n).op z = z ∧ ‖x - z‖ < ε
  total : ∀ x, (∀ n, (P n).op x = 0) → x = 0

theorem ladder_exists (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SeparableSpace E] : Nonempty (Ladder E) := by
  let a := denseSeq E
  choose f hf using fun n ↦ norming (a n)
  choose next hnext using fun (n : ℕ) (Q : SmallProj E) ↦ Q.step (a n) (ev (f n))
  let P : ℕ → SmallProj E := Nat.rec default next
  have hh (n : ℕ) : P n ≤ P (n+1) ∧ Lifts (P n) (P (n+1)) ∧
      (P (n+1)).op (a n) = a n ∧ ∀ z, ev (f n) ((P (n+1)).op z) = ev (f n) z :=
    hnext n (P n)
  have pick (x : E) (ε : ℝ) (hε : 0 < ε) : ∃ n, ‖x - a n‖ < ε := by
    obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq E) x ε hε
    exact ⟨n, by rw [← dist_eq_norm]; exact hn⟩
  refine ⟨P, fun x ↦ rfl, monotone_nat_of_le_succ (fun n ↦ (hh n).1),
    fun n ↦ (hh n).2.1, ?_, ?_⟩
  · intro x ε hε
    obtain ⟨n,hn⟩ := pick x ε hε
    exact ⟨n+1,a n,(hh n).2.2.1,hn⟩
  · intro x hx
    by_contra hn
    obtain ⟨n,h⟩ := pick x (‖x‖/3) (by positivity)
    have hv := (hh n).2.2.2 x
    rw [hx (n+1), map_zero] at hv
    have hu := (abs_le.mp (ev_sub_le (f n) x (a n))).1
    linarith [hf n,norm_le_norm_sub_add x (a n),norm_pos_iff.mpr hn]

namespace Ladder

variable (L : Ladder E)

def diff (n : ℕ) : E →L[ℝ] E := (L.P (n+1)).op - (L.P n).op

theorem diff_apply (n : ℕ) (x : E) :
    L.diff n x = (L.P (n+1)).op x - (L.P n).op x := rfl

theorem diff_finite (n : ℕ) : FiniteDimensional ℝ (imL (L.diff n)) := by
  letI := (L.P (n+1)).small
  apply Submodule.finiteDimensional_of_le (S₂ := imL (L.P (n+1)).op)
  rintro _ ⟨z,rfl⟩
  refine ⟨L.diff n z,?_⟩
  change (L.P (n+1)).op (L.diff n z) = L.diff n z
  rw [diff_apply, map_sub, twice, (L.mono n.le_succ).2]

theorem diff_proj (n : ℕ) (x : E) : L.diff n (L.diff n x) = L.diff n x := by
  simp only [diff_apply, map_sub, twice, (L.mono n.le_succ).1, (L.mono n.le_succ).2,
    sub_self, sub_zero]

theorem diff_orth (n m : ℕ) (hne : n ≠ m) (x : E) : L.diff n (L.diff m x) = 0 := by
  rw [diff_apply, diff_apply, map_sub, map_sub]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [(L.mono (Nat.succ_le_succ h.le)).1, (L.mono h).1,
      (L.mono (h.le.trans m.le_succ)).1, (L.mono h.le).1, sub_self, sub_self, sub_zero]
  · rw [(L.mono (Nat.succ_le_succ h.le)).2, (L.mono (h.le.trans n.le_succ)).2,
      (L.mono h).2, (L.mono h.le).2, sub_self]

theorem total_tail (x : E) (n : ℕ) (h : ∀ m ≥ n, L.diff m x = 0) :
    (L.P n).op x = x := by
  have he (m : ℕ) (hm : n ≤ m) : (L.P m).op x = (L.P n).op x := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ k hk ih => exact (sub_eq_zero.mp (h k hk)).trans ih
  apply sub_eq_zero.mp
  apply L.total
  intro m
  rw [map_sub]
  rcases le_total m n with hm | hm
  · rw [(L.mono hm).1,sub_self]
  · rw [(L.mono hm).2,he m hm,sub_self]

theorem diff_strong (x : E) (g : StrongDual ℝ E)
    (h : ∀ i, L.diff i x = 0 ∨ ∀ y, g (L.diff i y) = 0) : g x = 0 := by
  have hg (n : ℕ) : g ((L.P n).op x) = 0 := by
    induction n with
    | zero => rw [L.zero, map_zero]
    | succ k ih =>
      have hd : g (L.diff k x) = 0 := by
        rcases h k with hk | hk
        · rw [hk,map_zero]
        · exact hk x
      rwa [diff_apply, map_sub, ih, sub_zero] at hd
  by_cases ht : ∃ n, ∀ m ≥ n, L.diff m x = 0
  · obtain ⟨n,hn⟩ := ht
    rw [← L.total_tail x n hn, hg]
  push Not at ht
  by_contra hx
  have hp := norm_pos_iff.mpr hx
  have hdiv : 0 < 3 * (‖g‖ + 1) := by positivity
  obtain ⟨n,z,hz,hclose⟩ := L.approx x (‖g x‖ / (3 * (‖g‖ + 1))) (by positivity)
  obtain ⟨m,hm,hd⟩ := ht n
  have hzero := (h m).resolve_left hd
  have hz' := fixed (L.mono hm) hz
  obtain ⟨w,hw,hv,hn⟩ := L.lift m (x-z)
  let u := z+w
  have hu : (L.P (m+1)).op u = u := by
    rw [show u = z+w from rfl, map_add, hw, fixed (L.mono (hm.trans m.le_succ)) hz]
  have hv' : (L.P m).op u = (L.P m).op x := by
    unfold u
    rw [map_add, hv, map_sub, hz', add_sub_cancel]
  have hgu := hzero u
  rw [diff_apply, hu, hv', map_sub, hg, sub_zero] at hgu
  have hgx : ‖g x‖ ≤ ‖g‖ * ‖x-u‖ := by
    simpa only [map_sub,hgu,sub_zero] using g.le_opNorm (x-u)
  have hnorm : ‖x-u‖ ≤ 3 * ‖x-z‖ := by
    unfold u
    rw [← sub_sub]
    linarith [norm_sub_le (x-z) w]
  have he := mul_le_mul_of_nonneg_left hnorm (norm_nonneg g)
  linarith [(lt_div_iff₀ hdiv).mp hclose,norm_nonneg (x-z)]

end Ladder
end SmallProj

theorem separable_bands [SeparableSpace E] : Nonempty (Bands E) := by
  obtain ⟨L⟩ := SmallProj.ladder_exists E
  exact ⟨⟨ULift.{u} ℕ, fun i ↦ L.diff i.down, fun i ↦ L.diff_finite i.down,
    fun i ↦ L.diff_proj i.down,
    fun i j h ↦ L.diff_orth i.down j.down (fun e ↦ h (ULift.ext _ _ e)),
    fun x g h ↦ L.diff_strong x g (fun n ↦ h ⟨n⟩)⟩⟩

end Kalton
