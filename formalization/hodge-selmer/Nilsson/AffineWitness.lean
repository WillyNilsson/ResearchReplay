module

public import Nilsson.AffineBridge
public import Mathlib.Basic.Real.Basic

/-!
The coordinate wave test with actual real parameters. The displayed
test uses the horizontal and mixed coordinates in the shear coinvariants.
We also exhibit the strict changes of page on the homology quotient.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine

variable {m r : ℕ}

def WaveTest (τ : Fin m → ℝ) (X : Normal ℚ m) : Prop :=
  (∀ j t, ((Jn X j t : ℚ) : ℝ) - ((Jn X t j : ℚ) : ℝ) = 0) ∧
  (∀ j i : Fin m, i.val = 0 ∨ i.val = j.val + 1 →
    ((dn X j i : ℚ) : ℝ) - ((bn X i j : ℚ) : ℝ) - τ i * ((Jn X i j : ℚ) : ℝ) = 0)

def IrrationalParams (τ : Fin m → ℝ) : Prop := ∀ i (a : ℚ), τ i ≠ (a : ℝ)

theorem depth_one (i j : Fin m) : depth i j < 2 ↔ i.val = 0 ∨ i.val = j.val+1 := by
  unfold depth bottom
  split <;> omega

theorem wave_test_iff (τ : Fin m → ℝ) (hτ : IrrationalParams τ) (X : Normal ℚ m) :
    WaveTest τ X ↔ OnPage 2 X := by
  constructor
  · rintro ⟨hs,hm⟩
    have hh (j i : Fin m) (hi : i.val = 0 ∨ i.val = j.val + 1) :
        dn X j i = bn X i j ∧ Jn X i j = 0 := by
      have e := sub_eq_zero.mp (hm j i hi)
      have hz : Jn X i j = 0 := by
        by_contra hn
        apply hτ i ((dn X j i - bn X i j) / Jn X i j)
        rw [Rat.cast_div,Rat.cast_sub,e,mul_div_cancel_right₀]
        exact_mod_cast hn
      rw [hz,Rat.cast_zero,mul_zero] at e
      exact ⟨Rat.cast_injective (sub_eq_zero.mp e),hz⟩
    exact ⟨fun j i h => (hh j i h).1,fun j t => Rat.cast_injective (sub_eq_zero.mp (hs j t)),
      fun i j h => (hh j i ((depth_one _ _).mp h)).2⟩
  intro h
  exact ⟨fun j t => by rw [h.symmetric j t,sub_self],fun j i hi => by
    rw [h.mixed j i hi,h.support i j ((depth_one _ _).mpr hi)]
    simp⟩

theorem wave_class_iff (τ : Fin m → ℝ) (hτ : IrrationalParams τ) (q : TangentH1 ℚ m) :
    ClassLift (· ∈ filtration m 2) q ↔ WaveTest τ (normalEquiv ℚ m q) := by
  rw [class_page_iff le_rfl,wave_test_iff _ hτ]

theorem whole_wave_iff (τ : Fin m → ℝ) (q : TangentH1 ℚ m) :
    ClassLift (· = 0) q ↔ WaveTest τ (normalEquiv ℚ m q) ∧
      ∀ j t, Jn (normalEquiv ℚ m q) j t = 0 := by
  rw [class_full_iff]
  generalize normalEquiv ℚ m q = X
  constructor
  · rintro ⟨hm,hz⟩
    exact ⟨⟨by simp [hz],fun j i hi => by simp [hz,hm _ _ hi]⟩,hz⟩
  rintro ⟨⟨_,hx⟩,hz⟩
  refine ⟨fun j i hi => ?_,hz⟩
  have he := hx j i hi
  rw [hz,Rat.cast_zero,mul_zero,sub_zero,sub_eq_zero] at he
  exact Rat.cast_injective he

def tangentClass (A : Chain m) (hc : project A ∈ cycles ℚ m) : TangentH1 ℚ m :=
  Submodule.Quotient.mk (⟨project A,hc⟩ : cycles ℚ m)

theorem lift_representative (A : Chain m) (hc : project A ∈ cycles ℚ m) (hr : 2 ≤ r) :
    ClassLift (· ∈ filtration m r) (tangentClass A hc) ↔ Survives r A := by
  rw [class_page_iff hr,tangentClass,normalEquiv_mk,read_page hr A hc]
  rfl

theorem lift_final (j : Fin m) (hj : j.val+1 = m) (hm : 2 ≤ m)
    (c : ℚ) (hc : c ≠ 0) :
    ∃ h : project (c • single j j) ∈ cycles ℚ m,
      ∀ r ≥ 2, ClassLift (· ∈ filtration m r) (tangentClass (c • single j j) h) ↔ r ≤ m := by
  have h := (arbitrary_late _ hj 2 c hc).mpr hm
  have hcy : project (c • single j j) ∈ cycles ℚ m := (Survives.tests le_rfl h).diagonal
  refine ⟨hcy,fun r hr => ?_⟩
  rw [lift_representative _ _ hr,arbitrary_late _ hj _ c hc]

theorem strict_drop (hr : 2 ≤ r) (h : 2*r ≤ m ∨ r = m) :
    ∃ q : TangentH1 ℚ m, ClassLift (· ∈ filtration m r) q ∧
      ¬ ClassLift (· ∈ filtration m (r+1)) q := by
  rcases h with h | rfl
  · let j : Fin m := ⟨r-1,by omega⟩
    let t : Fin m := ⟨2*r-1,by omega⟩
    have hj : j.val+1 = r := by dsimp [j]; omega
    have ht : t.val+1 = 2*r := by dsimp [t]; omega
    have hjt : j < t := by omega
    have hs := (pair_survival _ _ hjt r 1 one_ne_zero).mpr (by omega)
    have hc : project ((1:ℚ) • (single j t + single t j)) ∈ cycles ℚ m :=
      (Survives.tests hr hs).diagonal
    refine ⟨tangentClass _ hc,(lift_representative _ _ hr).mpr hs,?_⟩
    rw [lift_representative _ _ (by omega),pair_survival _ _ hjt _ _ one_ne_zero]
    omega
  obtain ⟨h,hh⟩ := lift_final (m := r) ⟨r-1,by omega⟩ (by simp; omega) hr 1 one_ne_zero
  exact ⟨tangentClass _ h,(hh _ hr).mpr le_rfl,fun e => by
    have := (hh _ (by omega)).mp e
    omega⟩

end Nilsson.Affine
