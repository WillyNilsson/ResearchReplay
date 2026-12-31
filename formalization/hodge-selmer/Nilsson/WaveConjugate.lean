module

public import Nilsson.WaveLower
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! A direct proof of the weight-one representation calculation of
lem:abstract. A degree −1 operator commuting with E sends a primitive of
weight m to a primitive of weight m−1 plus E times one of weight m+1. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wave
open Module LinearMap
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

lemma coeff_both (m i : ℕ) :
    coeff (m+1) (i+1) = -((i:ℝ)+1) * coeff m i := by
  unfold coeff
  rw [Nat.add_sub_add_right, Nat.factorial_succ, pow_succ]
  push_cast
  ring

lemma coeff_up (m i : ℕ) (h : i ≤ m) :
    ((m:ℝ)+1-i) * coeff (m+1) i = coeff m i := by
  rw [show (m:ℝ)+1-i = ↑(m-i:ℕ)+1 by rw [Nat.cast_sub h]; ring]
  unfold coeff
  rw [show m+1-i = m-i+1 by omega, Nat.factorial_succ]
  push_cast
  have hn : (0:ℝ) < (m-i).factorial := by exact_mod_cast (m-i).factorial_pos
  field_simp

variable {X : Axis V} {D : End ℝ V}

lemma Step.split (h : Step X D) {m : ℕ} {u : V} (hu : u ∈ X.prim m) :
    ∃ z ∈ X.prim (m+1), ∃ y : V, D u = y + X.E z ∧
      (m = 0 → y = 0) ∧ (∀ n, m = n+1 → y ∈ X.prim n) := by
  have hg := h.lower _ _ hu.1
  have hs := X.grade_pow hg m
  rw [show (m:ℤ)-1-2*m = -↑(m+1:ℕ) by omega] at hs
  obtain ⟨z,hz,hze⟩ := (X.hard (m+1)).surjOn hs
  change (X.E^(m+1)) z = (X.E^m) (D u) at hze
  have hk : (X.E^(m+1+1)) z = 0 := by
    have hu' : (X.E^(m+1)) u = 0 := hu.2
    rw [step_pow,hze,← step_pow,← inter _ _ h.comm, hu',map_zero]
  let y := D u - X.E z
  have hy : (X.E^m) y = 0 := by unfold y; rw [map_sub,advance,hze,sub_self]
  refine ⟨z,⟨hz,hk⟩,y,(sub_add_cancel _ _).symm,?_,?_⟩
  · intro hm
    simpa [hm] using hy
  intro n hn
  have hzn := X.lower _ _ hz
  rw [show ((m+1:ℕ):ℤ)-2 = n by omega] at hzn
  rw [show (m:ℤ)-1 = n by omega] at hg
  rw [hn] at hy
  exact ⟨(X.G n).sub_mem hg hzn,hy⟩

namespace Rotation
variable (R : Rotation X)

def adjust (m i : ℕ) (x : V) :=
  R.F ((X.E^i) x) - ((i:ℝ)*(m+1-i)) • (X.E^(i-1)) x

theorem adjust_add (m i : ℕ) (x y : V) :
    R.adjust m i (x+y) = R.adjust m i x + R.adjust m i y := by
  simp only [adjust,map_add,smul_add,add_sub_add_comm]

theorem adjust_low {n : ℕ} {y : V} (hy : y ∈ X.prim n) {i : ℕ} (hi : i ≤ n+1) :
    R.w (R.adjust (n+1) i y) = coeff (n+1) i • (X.E^(n+1-i)) y := by
  cases i with
  | zero =>
    have hy' : (X.E^(n+1)) y = 0 := hy.2
    simp [adjust,R.F_zero hy,hy']
  | succ i =>
    have hh : R.adjust (n+1) (i+1) y = (-((i:ℝ)+1)) • (X.E^i) y := by
      rw [adjust, R.F_succ hy i (by omega), Nat.add_sub_cancel]
      push_cast
      module
    rw [hh,map_smul,R.rule n i (by omega) y hy,smul_smul,coeff_both,
      Nat.add_sub_add_right]

theorem adjust_high {m : ℕ} {z : V} (hz : z ∈ X.prim (m+1)) {i : ℕ} (hi : i ≤ m) :
    R.w (R.adjust m i (X.E z)) = coeff m i • (X.E^(m-i)) (X.E z) := by
  have hh : R.adjust m i (X.E z) = ((m:ℝ)+1-i) • (X.E^i) z := by
    rw [adjust, advance, R.F_succ hz i (by omega)]
    cases i with
    | zero => simp
    | succ i =>
      rw [advance, Nat.succ_sub_one]
      push_cast
      module
  rw [hh,map_smul,R.rule _ _ (by omega) z hz,smul_smul,coeff_up m i hi,advance,
    show m+1-i = m-i+1 by omega]

theorem F_all {m : ℕ} {x : V} (hx : x ∈ X.prim m) (i : ℕ) (hi : i ≤ m) :
    R.F ((X.E^i) x) = ((i:ℝ)*(m+1-i)) • (X.E^(i-1)) x := by
  cases i with
  | zero => simp [R.F_zero hx]
  | succ i =>
    rw [R.F_succ hx i (by omega), Nat.succ_sub_one]
    push_cast
    module

theorem rotate_step (h : Step X D) : R.conjugate D = R.F * D - D * R.F := by
  apply LinearMap.ext
  intro u
  refine X.strings (fun x => R.conjugate D x = (R.F * D - D * R.F) x)
    (by simp) (fun x y hx hy => by rw [map_add,hx,hy,map_add]) ?_ u
  intro m i hi x hx
  apply R.w.injective
  rw [R.turn_conj, R.rule m i hi x hx, map_smul, inter _ _ h.comm,
    LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, R.F_all hx i hi,
    map_smul, inter _ _ h.comm, inter _ _ h.comm]
  change coeff m i • (X.E^(m-i)) (D x) = R.w (R.adjust m i (D x))
  obtain ⟨z,hz,y,hx',h0,hy⟩ := h.split hx
  rw [hx', R.adjust_add, map_add, map_add, smul_add, R.adjust_high hz hi]
  cases m with
  | zero => simp [h0 rfl, adjust]
  | succ n => rw [R.adjust_low (hy n rfl) hi]

end Rotation
end Nilsson.Wave

