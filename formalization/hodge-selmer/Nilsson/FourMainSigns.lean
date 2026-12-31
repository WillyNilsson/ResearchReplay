module

public import Nilsson.FourMainSpectrum
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Choosing the conjugate shifts and checking J² = −1 -/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain

open Module

structure Weights where
  S : Set ℚ
  inhabited : S.Nonempty
  traceZero : ∀ x, (∀ y ∈ S, y = x) → x = 0

def Weights.fits (X : Weights) := ∃ c : ℚ, ∀ x ∈ X.S, x+c = 1 ∨ x+c = -1

/-- Admissibility of every subproduct. Take any eigenvalue in
the complementary factor and shift by it. -/
theorem Weights.subproduct (X Y : Weights) (Z : Spectrum)
    (h : ∀ x ∈ X.S, ∀ y ∈ Y.S, x+y ∈ Z.S) : X.fits ∧ Y.fits := by
  obtain ⟨x,hx⟩ := X.inhabited
  obtain ⟨y,hy⟩ := Y.inhabited
  constructor
  · exact ⟨y + Z.c,fun u hu => by rw [← add_assoc]; exact Z.weight _ (h u hu y hy)⟩
  exact ⟨x + Z.c,fun v hv => by rw [← add_assoc,add_comm v]; exact Z.weight _ (h x hx v hv)⟩

theorem Weights.choose (X : Weights) (h : X.fits) (e : Bool) :
    ∃ Y : Spectrum, Y.S = X.S ∧ (¬ Y.Active → Y.c = (sign e : ℚ)) := by
  obtain ⟨c,hc⟩ := h
  let Z : Spectrum := ⟨X.S,c,X.inhabited,hc,X.traceZero⟩
  by_cases hz : Z.Active
  · exact ⟨Z,rfl,fun hn => (hn hz).elim⟩
  have he (x : ℚ) (hx : x ∈ X.S) : x + (sign e:ℚ) = 1 ∨ x + (sign e:ℚ) = -1 := by
    rw [Z.zero hz x hx]
    cases e <;> simp [sign]
  exact ⟨⟨X.S,(sign e:ℚ),X.inhabited,he,X.traceZero⟩,rfl,fun _ => rfl⟩

def Spectrum.mate (X : Spectrum) : Spectrum where
  S := {x | -x ∈ X.S}
  c := -X.c
  inhabited := by
    obtain ⟨x,hx⟩ := X.inhabited
    exact ⟨-x,show - -x ∈ X.S by rwa [neg_neg]⟩
  weight x hx := by
    rcases X.weight _ hx with h|h
    · right; linarith
    left; linarith
  traceZero x hx := by
    have hh : -x = 0 := X.traceZero (-x) (by
      intro y hy
      have h := hx (-y) (show - -y ∈ X.S by rwa [neg_neg])
      linarith)
    exact neg_eq_zero.mp hh

/-- Prescribed signs simultaneously, with the opposite signs on
conjugate embeddings. -/
theorem choose_signs {I : Type*} (X : I → Weights) (h : ∀ i, (X i).fits) (e : I → Bool) :
    ∃ Y : I × Bool → Spectrum, ∀ i,
      (Y (i,true)).S = (X i).S ∧
      (Y (i,false)).S = {x | -x ∈ (X i).S} ∧
      (Y (i,false)).c = -(Y (i,true)).c ∧
      (¬ (Y (i,true)).Active → (Y (i,true)).c = (sign (e i):ℚ)) := by
  choose Z hz using fun i => (X i).choose (h i) (e i)
  refine ⟨fun p => if p.2 then Z p.1 else (Z p.1).mate,fun i => ?_⟩
  exact ⟨(hz i).1,by change {x | -x ∈ (Z i).S} = _; rw [(hz i).1],rfl,(hz i).2⟩

/-- Check the square on an eigenbasis of the complexification.
The scalar in the exponential convention is i times the shift. -/
theorem shifted_square {E ι : Type*} [AddCommGroup E] [Module ℂ E]
    (e : Basis ι ℂ E) (R : Module.End ℂ E) (X : Spectrum)
    (w : ι → ℚ) (weight : ∀ i, w i ∈ X.S)
    (eigen : ∀ i, R (e i) = ((w i:ℂ)*Complex.I) • e i) :
    let J := R + ((X.c:ℂ)*Complex.I) • (LinearMap.id : Module.End ℂ E)
    ∀ x, J (J x) = -x := by
  let J := R + ((X.c:ℂ)*Complex.I) • (LinearMap.id : Module.End ℂ E)
  have he (i) : J (e i) = (((w i+X.c:ℚ):ℂ)*Complex.I) • e i := by
    simp [J,eigen,add_mul,add_smul]
  have h : J.comp J = -LinearMap.id := by
    apply e.ext
    intro i
    rw [LinearMap.comp_apply,he,map_smul,he,smul_smul]
    rcases X.weight _ (weight i) with h|h <;> simp [h]
  exact fun x => LinearMap.congr_fun h x

end Nilsson.FourMain

#print axioms Nilsson.FourMain.Weights.subproduct
#print axioms Nilsson.FourMain.choose_signs
#print axioms Nilsson.FourMain.shifted_square
