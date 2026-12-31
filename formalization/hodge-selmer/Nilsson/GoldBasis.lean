module

public import Nilsson.GoldPolar
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The displayed four-column basis in §10.1

Give the explicit coordinates in the ramified coefficient basis. This
also identifies the exact denominator needed for the isogeny lattice:
four always suffices and two fails.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Goldfeld
open Corner

variable {K : Type*} [Field K] [CharZero K] {O : Subring K} {u : K}

def standard (O : Subring K) (z : Square K) : Prop :=
  ∀ i, (z i).1 ∈ O ∧ (z i).2 ∈ O

/-- Product by π, on one pair of coefficients. -/
def pi (u : K) (z : K × K) : K × K := (2*u*z.2, z.1)

/-- The four columns displayed after (S1), written as a map on coefficient
pairs. The last row is [1,2,π+2,2π]. -/
def expansion (u : K) (z : Square K) : Square K
  | c00 => z c00
  | c10 => z c00 + (2 : K) • z c10
  | c01 => z c00 + pi u (z c01)
  | c11 => z c00 + (2 : K) • z c10 + pi u (z c01) + (2 : K) • z c01 +
      (2 : K) • pi u (z c11)

private def coordinates (u : K) (x : Square K) : Square K
  | c00 => x c00
  | c10 => (V₀ x, ((x c10).2 - (x c00).2)/2)
  | c01 => ((x c01).2 - (x c00).2, ((x c01).1 - (x c00).1)/(2*u))
  | c11 => (((x c11).2 - (x c01).2 - (x c10).2 + (x c00).2)/2 -
              ((x c01).1 - (x c00).1)/(2*u),
      ((x c11).1 - (x c10).1 - (x c01).1 + (x c00).1 -
        2*((x c01).2 - (x c00).2))/(4*u))

theorem expansion_injective (hu : u ≠ 0) : Function.Injective (expansion u) := by
  suffices h : Function.LeftInverse (coordinates u) (expansion u) from h.injective
  intro z
  funext i
  cases i <;> apply Prod.ext <;>
    simp only [coordinates, V₀, expansion, pi, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> first | ring1 | (field_simp; ring)

omit [CharZero K] in
private theorem parameterization (u : K) (z : Square K) :
    expansion u z = corners (z c00).1 (z c00).2 (z c10).1 (z c10).2
      (u * (z c01).2) (z c01).1 ((z c10).2 + (z c01).2 + (z c11).1)
      (u * (z c11).2) := by
  funext i
  cases i <;> apply Prod.ext <;>
    simp only [corners, expansion, pi, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

theorem expansion_mem (hu : Ramified O u) {z : Square K} (hz : standard O z) :
    S1 O (expansion u z) := by
  rw [parameterization]
  exact corners_mem (hz c00).1 (hz c00).2 (hz c10).1 (hz c10).2
    (O.mul_mem hu.integral (hz c01).2) (hz c01).1
    (O.add_mem (O.add_mem (hz c10).2 (hz c01).2) (hz c11).1)
    (O.mul_mem hu.integral (hz c11).2)

/-- Existence and uniqueness of integral coefficients in the displayed
ramified basis. -/
theorem displayed_basis (hu : Ramified O u) (x : Square K) :
    S1 O x ↔ ∃! z, standard O z ∧ expansion u z = x := by
  constructor
  · intro hx
    obtain ⟨a,ha,b,hb,c,hc,d,hd,e,he,f,hf,g,hg,h,hh,rfl⟩ := hx.coordinates
    let z : Square K
      | c00 => (a,b)
      | c10 => (c,d)
      | c01 => (f,u⁻¹*e)
      | c11 => (g-d-u⁻¹*e,u⁻¹*h)
    have hz : standard O z := by
      intro i
      cases i
      · exact ⟨ha,hb⟩
      · exact ⟨hc,hd⟩
      · exact ⟨hf,O.mul_mem hu.inv he⟩
      · exact ⟨O.sub_mem (O.sub_mem hg hd) (O.mul_mem hu.inv he), O.mul_mem hu.inv hh⟩
    have hex : expansion u z = corners a b c d e f g h := by
      rw [parameterization]
      simp only [z, mul_inv_cancel_left₀ hu.unit]
      rw [show d + u⁻¹*e + (g-d-u⁻¹*e) = g by ring]
    exact ⟨z,⟨hz,hex⟩,fun w hw => expansion_injective hu.unit (hw.2.trans hex.symm)⟩
  · rintro ⟨z,⟨hz,rfl⟩,_⟩
    exact expansion_mem hu hz


/-- Multiplication by four sends the entire standard integral lattice
into ℒ. -/
theorem four_mem {x : Square K} (hx : standard O x) : S1 O ((4 : K) • x) := by
  have two := ofNat_mem O 2
  have four := ofNat_mem O 4
  have eq (i : Corner) : ((4 : K) • x) i = (4*(x i).1,4*(x i).2) := rfl
  constructor
  · exact fun i => ⟨O.mul_mem four (hx i).1, O.mul_mem four (hx i).2⟩
  · convert O.mul_mem two (O.sub_mem (hx c10).1 (hx c00).1) using 1
    simp only [V₀, eq]
    ring
  · convert O.mul_mem two (O.sub_mem (hx c11).1 (hx c01).1) using 1
    simp only [V₁, eq]
    ring
  · convert O.mul_mem two (O.sub_mem (hx c01).1 (hx c00).1) using 1
    simp only [eq]
    ring
  · convert O.mul_mem two (O.sub_mem (hx c10).2 (hx c00).2) using 1
    simp only [eq]
    ring
  · convert O.mul_mem two (O.sub_mem (hx c11).2 (hx c01).2) using 1
    simp only [eq]
    ring
  · convert O.add_mem (O.sub_mem (O.sub_mem (hx c11).1 (hx c01).1)
      (O.sub_mem (hx c10).1 (hx c00).1))
      (O.mul_mem two (O.sub_mem (hx c01).2 (hx c00).2)) using 1
    simp only [V₀,V₁,eq]
    ring

/-- Two does not suffice in the presence of a binary residue map. -/
theorem two_fails (ρ : O →+* ZMod 2) :
    ∃ x : Square K, standard O x ∧ ¬S1 O ((2 : K) • x) := by
  let x : Square K
    | c00 => (0,0)
    | c10 => (0,0)
    | c01 => (0,0)
    | c11 => (1,0)
  have hx : standard O x := by
    intro i
    cases i <;> simp [x]
  refine ⟨x,hx,fun hs => ?_⟩
  have h : ((↑(1 : O) : K) - ↑(0 : O)) / 2 ∈ O := by
    convert hs.matchV using 1
    simp only [V₀,V₁,Pi.smul_apply,x,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      Subring.coe_one,Subring.coe_zero]
    ring
  have e := red_eq ρ h
  rw [map_one,map_zero] at e
  exact one_ne_zero e

end Nilsson.Goldfeld
end

