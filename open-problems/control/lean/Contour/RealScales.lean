import Contour.Main
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Real scales, exponential bounds, and the linear-control separation

Word distances are integers. The floor convention below therefore gives
exactly the definitions at positive real scales and nonnegative diameters.
-/

noncomputable section
namespace Contour
open Classical
open scoped Pointwise

variable {G : Type} [Group G] {T W : G} {q r s D E : ℕ}

theorem Colors.loosen (h : Colors T W q r D) (hle : D ≤ E) : Colors T W q r E := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun x y p ↦ enlarge hle (hc x y p)⟩

def ColorsR (T W : G) (q : ℕ) (r D : ℝ) : Prop :=
  Colors T W q ⌊r⌋₊ ⌊D⌋₊

def OrdinaryOne (T W : G) : Prop :=
  ∀ r : ℝ, 1 ≤ r →
    (∃ D : ℝ, 0 < D ∧ ColorsR T W 2 r D) ∧ (∀ D : ℝ, ¬ColorsR T W 1 r D)

theorem Example.ordinary (h : Example T W) : OrdinaryOne T W := by
  intro r hr
  have hpos : 1 ≤ ⌊r⌋₊ := Nat.le_floor (by simpa using hr)
  obtain ⟨⟨D,hd⟩,hl⟩ := h.dimension _ hpos
  refine ⟨⟨(D+1 : ℕ),by positivity,?_⟩,fun D ↦ hl ⌊D⌋₊⟩
  rw [ColorsR,Nat.floor_natCast]
  exact hd.loosen (by omega)

private theorem nextFloor (D : ℝ → ℝ) (hD : Monotone D) (r : ℝ) :
    ⌊D r⌋₊ ≤ ⌊D (⌊r⌋₊+1)⌋₊ :=
  Nat.floor_mono (hD (Nat.lt_floor_add_one r).le)

private theorem halfFloor {r : ℝ} (hr : 0 ≤ r) : ⌊r⌋₊/2 ≤ ⌊r/2⌋₊ := by
  apply Nat.le_floor
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply le_trans _ (Nat.floor_le hr)
  exact_mod_cast Nat.div_mul_le_self ⌊r⌋₊ 2

/-- The uniform conclusions at all real scales from 40 onwards. -/
theorem prescribed_real (D F : ℝ → ℝ) (hD : Monotone D) (hF : Monotone F) :
    ∃ (G : Type) (_ : Group G) (T W : G), Example T W ∧ OrdinaryOne T W ∧
      ∀ r : ℝ, 40 ≤ r →
        (∀ q : ℕ, ColorsR T W q r (D r) → (2:ℝ)^(r/40) ≤ q) ∧
        (∃ q : ℕ, (q:ℝ) ≤ (4:ℝ)^(r+1) ∧ ColorsR T W q r (D r)) ∧
        (∀ A : Finset G, A.Nonempty → (A.card:ℝ) ≤ F r →
          ((2:ℝ)^(r/40)-1) * A.card <
            ((enlargeSet T W A ⌊r/2⌋₊).card:ℝ)) := by
  obtain ⟨G,inst,T,W,hg,hmain⟩ := prescribed
    (fun s : ℕ ↦ ⌊D (s+1)⌋₊) (fun s : ℕ ↦ ⌊F (s+1)⌋₊)
  refine ⟨G,inst,T,W,hg,hg.ordinary,?_⟩
  intro r hr
  have hr' : 0 ≤ r := by linarith
  obtain ⟨n,hn,lo,_,grow⟩ := hmain ⌊r⌋₊ (Nat.le_floor (by norm_num; exact hr))
  have hl : (2:ℝ)^(r/40) ≤ ((2^n : ℕ):ℝ) := by
    have hh := (Nat.floor_lt hr').mp hn
    push_cast at hh
    push_cast
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine ⟨?_,?_,?_⟩
  · intro q hq
    have hc : Colors T W q ⌊r⌋₊ ⌊D r⌋₊ := hq
    exact hl.trans (Nat.cast_le.mpr (lo _ (hc.loosen (nextFloor D hD r))))
  · refine ⟨4^(⌊r⌋₊+1),?_,upper ..⟩
    push_cast
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith [Nat.floor_le hr'])
  intro A ha hac
  have hx := grow A ha ((Nat.le_floor hac).trans (nextFloor F hF r))
  have hh : enlargeSet T W A (⌊r⌋₊/2) ⊆ enlargeSet T W A ⌊r/2⌋₊ :=
    Finset.mul_subset_mul (fun _ hx ↦ hx) (fun _ hy ↦ enlarge (halfFloor hr') hy)
  have hc : ((((2^n-1)*A.card : ℕ)):ℝ) < ((enlargeSet T W A ⌊r/2⌋₊).card:ℝ) :=
    Nat.cast_lt.mpr (hx.trans_le (Finset.card_le_card hh))
  apply lt_of_le_of_lt _ hc
  rw [Nat.cast_mul,Nat.cast_sub (by have := Nat.lt_two_pow_self (n := n); omega),Nat.cast_one]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_right hl _) (by positivity)

/-- One group defeats every exponential diameter control, uniformly beyond
a threshold which may depend on the constants. -/
theorem all_exponentials :
    ∃ (G : Type) (_ : Group G) (T W : G), Example T W ∧ OrdinaryOne T W ∧
      ∀ A B : ℝ, ∃ R : ℝ, ∀ r : ℝ, R ≤ r →
        ∀ q : ℕ, ColorsR T W q r (A * Real.exp (B*r)) → (2:ℝ)^(r/40) ≤ q := by
  let D (x : ℝ) := Real.exp ((max x 0)^2)
  have hD : Monotone D := by
    intro x y h
    exact Real.exp_le_exp.mpr (pow_le_pow_left₀ (le_max_right _ _) (max_le_max h le_rfl) _)
  obtain ⟨G,inst,T,W,hg,ho,h⟩ := prescribed_real D D hD hD
  refine ⟨G,inst,T,W,hg,ho,?_⟩
  intro A B
  refine ⟨max 40 (max A (B+1)),?_⟩
  intro r hr q hc
  obtain ⟨h40,hh⟩ := max_le_iff.mp hr
  obtain ⟨ha,hb⟩ := max_le_iff.mp hh
  have hr' : 0 ≤ r := by linarith
  have he : A * Real.exp (B*r) ≤ D r := by
    calc
      _ ≤ Real.exp A * Real.exp (B*r) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp A]) (Real.exp_pos _).le
      _ ≤ D r := by
        unfold D
        rw [←Real.exp_add,max_eq_left hr',Real.exp_le_exp]
        nlinarith [mul_le_mul_of_nonneg_right hb hr']
  unfold ColorsR at hc
  exact (h r h40).1 q (hc.loosen (Nat.floor_mono he))

/-- The finitely generated group separates the two linear-control notions.
Two colors suffice at unbounded scales with constant 24. For any proposed
linear constant and number of colors there are arbitrarily large failures. -/
theorem linear_gap :
    ∃ (G : Type) (_ : Group G) (T W : G), Example T W ∧ OrdinaryOne T W ∧
      (∀ R : ℝ, ∃ r : ℝ, R < r ∧ ColorsR T W 2 r (24*r)) ∧
      (∀ C R : ℝ, ∀ q : ℕ, ∃ r : ℝ, R < r ∧ ¬ColorsR T W q r (C*r)) := by
  obtain ⟨G,inst,T,W,hg,h⟩ := oscillation fun n ↦ n^2
  refine ⟨G,inst,T,W,hg,hg.ordinary,?_,?_⟩
  · intro R
    obtain ⟨r,hr,hc⟩ := (h ⌈R⌉₊).1
    refine ⟨r,(Nat.le_ceil R).trans_lt (Nat.cast_lt.mpr hr),?_⟩
    unfold ColorsR
    rw [Nat.floor_natCast,←show ((24*r : ℕ):ℝ) = 24*(r:ℝ) by push_cast; rfl,
      Nat.floor_natCast]
    exact hc
  intro C R q
  obtain ⟨n,hn,hl⟩ := (h (⌈R⌉₊+⌈C⌉₊+20*q)).2
  let s := 20*n
  have hr : R < (s:ℝ) := (Nat.le_ceil R).trans_lt (Nat.cast_lt.mpr (by unfold s; omega))
  have hc : C ≤ (s:ℝ) := (Nat.le_ceil C).trans (Nat.cast_le.mpr (by unfold s; omega))
  refine ⟨s,hr,?_⟩
  intro hcol
  unfold ColorsR at hcol
  rw [Nat.floor_natCast] at hcol
  have hh : ⌊C*(s:ℝ)⌋₊ ≤ s^2 := by
    apply Nat.floor_le_of_le
    rw [Nat.cast_pow,sq]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  have he := hl q (hcol.loosen hh)
  have := Nat.lt_two_pow_self (n := n)
  omega

end Contour
