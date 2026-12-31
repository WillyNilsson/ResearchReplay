module

public import Nilsson.MomentBox
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Recover a symmetric matrix from the cusp code

Within one fixed d = gcd(q,B₁₁), the first row and binary minor
determine the diagonal product. Combine the two residue calculations
for the remaining ternary block, then recover the integer entries.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Moment

variable {H u v ε : ℝ} {q d : ℕ} {A B : Mat}

theorem Member.ternary_block (m : Member H u v q B) (hd : d ∣ q) :
    Block d (ternary B) :=
  fun i j k => dvd_trans (Int.ofNat_dvd.mpr hd) (m.special i.succ j.succ k.succ)

theorem Member.ternary_dvd (a : Member H u v q A) (b : Member H u v q B)
    (s : Slice H u v q d) (hb : firstDivisor q B = d)
    (hr : ∀ i, A 0 i = B 0 i) (hl : label d (ternary A) = label d (ternary B))
    (i j : Fin 3) : (q : ℤ) ∣ A i.succ j.succ - B i.succ j.succ := by
  have H := b.congr.completion s.sqfree a.congr hr i.succ j.succ
  rw [hb] at H
  have G := label_congruent s.d_sqfree (a.ternary_block s.divides)
    (b.ternary_block s.divides) hl i j
  have hc : Nat.Coprime (q/d) d := Nat.coprime_of_squarefree_mul (by
    rw [Nat.div_mul_cancel s.divides]; exact s.sqfree)
  have he := hc.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp H) (Int.natCast_dvd.mp G)
  rw [Nat.div_mul_cancel s.divides] at he
  exact Int.natCast_dvd.mpr he

/-- Injectivity on every occupied first-divisor slice. -/
theorem encode_injective (hε : 0 < ε) (s : Slice H u v q d)
    (a : Member H u v q A) (b : Member H u v q B)
    (ha : firstDivisor q A = d) (hb : firstDivisor q B = d)
    (he : encode hε s A a = encode hε s B b) : A = B := by
  simp only [encode, Prod.mk.injEq, Fin.mk.injEq, Subtype.mk.injEq] at he
  obtain ⟨⟨hs,hdiv⟩,hl,h01,hM,h02,h03,h12,h13,h22,h23,h33⟩ := he
  have hrow (i : Fin 4) : (d : ℤ) ∣ A 0 i - B 0 i := by
    exact dvd_sub (ha ▸ a.congr.first_row s.sqfree i) (hb ▸ b.congr.first_row s.sqfree i)
  have e01 := recover_quotient (hrow 1) h01
  have e02 := recover_quotient (hrow 2) h02
  have e03 := recover_quotient (hrow 3) h03
  have eM := recover_quotient (dvd_sub a.congr.dvd_corner b.congr.dvd_corner) hM
  have ep : A 0 0 * A 1 1 = B 0 0 * B 1 1 := by
    rw [corner,corner,e01] at eM
    exact sub_right_inj.mp eM
  rw [ep] at hdiv
  have e00 := divisor_recover (b.diagonal s.toCusp) (show A 0 0 ∣ B 0 0 * B 1 1 by
    rw [← ep]; exact dvd_mul_right _ _) (dvd_mul_right _ _) hs hdiv
  rw [e00] at ep
  have e11 := mul_left_cancel₀ (left_ne_zero_of_mul (b.diagonal s.toCusp)) ep
  have hr (i : Fin 4) : A 0 i = B 0 i := by
    fin_cases i
    · exact e00
    · exact e01
    · exact e02
    · exact e03
  have H := a.ternary_dvd b s hb hr hl
  have e12 : A 1 2 = B 1 2 := recover_quotient (H 0 1) h12
  have e13 : A 1 3 = B 1 3 := recover_quotient (H 0 2) h13
  have e22 : A 2 2 = B 2 2 := recover_quotient (H 1 1) h22
  have e23 : A 2 3 = B 2 3 := recover_quotient (H 1 2) h23
  have e33 : A 3 3 = B 3 3 := recover_quotient (H 2 2) h33
  funext i j
  fin_cases i <;> fin_cases j <;> first
    | exact hr _
    | exact e11
    | exact e12
    | exact e13
    | exact e22
    | exact e23
    | exact e33
    | rw [a.symmetric, b.symmetric]; first | exact hr _ | exact e12 | exact e13 | exact e23

end Nilsson.Moment
end
