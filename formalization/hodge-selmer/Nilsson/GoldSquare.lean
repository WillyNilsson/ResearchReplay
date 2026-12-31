module

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Four-corner lattice of the ramified CM switch

The integral test of §10.1 of `twists.tex`. Work in an arbitrary characteristic
zero field K with coefficient subring O and uniformizer satisfying π² = 2u.
Each component of the old regular representation is handled separately.
The ordered pair at each corner records the coefficients of 1 and π.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Goldfeld

inductive Corner where
  | c00 | c10 | c01 | c11
  deriving DecidableEq

open Corner

abbrev Square (K : Type*) := Corner → K × K

variable {K : Type*} [Field K] [CharZero K] (O : Subring K)

/-- The needed unit and parity conditions on the ramified parameter. -/
structure Ramified (u : K) : Prop where
  integral : u ∈ O
  odd : (u - 1) / 2 ∈ O
  unit : u ≠ 0
  inv : u⁻¹ ∈ O
  norm : 1 - 2*u ≠ 0
  invNorm : (1 - 2*u)⁻¹ ∈ O

/-- The two horizontal carry digits in (S1), before reduction. -/
def V₀ (x : Square K) := ((x c10).1 - (x c00).1) / 2
def V₁ (x : Square K) := ((x c11).1 - (x c01).1) / 2

/-- Manuscript (S1). Equality modulo two means that the half-difference
is integral. The first three half-differences impose the common real
residue. The last line matches V₀ + h₀ with V₁ + h₁. -/
structure S1 (x : Square K) : Prop where
  integral : ∀ i, (x i).1 ∈ O ∧ (x i).2 ∈ O
  v0 : V₀ x ∈ O
  v1 : V₁ x ∈ O
  cross : ((x c01).1 - (x c00).1) / 2 ∈ O
  h0 : ((x c10).2 - (x c00).2) / 2 ∈ O
  h1 : ((x c11).2 - (x c01).2) / 2 ∈ O
  matchV : (V₁ x + (x c01).2 - (V₀ x + (x c00).2)) / 2 ∈ O

/-- Integral parameters for (S1) over the coefficient subring. -/
def corners (a b c d e f g h : K) : Square K
  | c00 => (a, b)
  | c10 => (a + 2*c, b + 2*d)
  | c01 => (a + 2*e, b + f)
  | c11 => (a + 2*e + 2*c + 2*f + 4*h, b + f + 2*g)

variable {O}

theorem corners_mem {a b c d e f g h : K}
    (ha : a ∈ O) (hb : b ∈ O) (hc : c ∈ O) (hd : d ∈ O)
    (he : e ∈ O) (hf : f ∈ O) (hg : g ∈ O) (hh : h ∈ O) :
    S1 O (corners a b c d e f g h) := by
  constructor
  · intro i
    cases i <;> constructor <;> simp only [corners] <;>
      repeat' first | assumption | apply O.add_mem | apply O.mul_mem | exact ofNat_mem O _
  · unfold V₀
    simp only [corners]
    convert hc using 1
    ring
  · unfold V₁
    simp only [corners]
    convert O.add_mem (O.add_mem hc hf) (O.mul_mem (ofNat_mem O 2) hh) using 1
    ring
  · simp only [corners]
    convert he using 1
    ring
  · simp only [corners]
    convert hd using 1
    ring
  · simp only [corners]
    convert hg using 1
    ring
  · simp only [V₁, V₀, corners]
    convert O.add_mem hf hh using 1
    ring

/-- Explicit parametrization. In these coordinates the real part of the
last corner is forced modulo four. -/
theorem S1.coordinates {x : Square K} (hx : S1 O x) :
    ∃ a ∈ O, ∃ b ∈ O, ∃ c ∈ O, ∃ d ∈ O, ∃ e ∈ O,
      ∃ f ∈ O, ∃ g ∈ O, ∃ h ∈ O, x = corners a b c d e f g h := by
  refine ⟨_, (hx.integral c00).1, _, (hx.integral c00).2, _, hx.v0,
    _, hx.h0, _, hx.cross, _, O.sub_mem (hx.integral c01).2 (hx.integral c00).2,
    _, hx.h1, _, O.sub_mem hx.matchV (O.sub_mem (hx.integral c01).2 (hx.integral c00).2), ?_⟩
  funext i
  cases i <;> apply Prod.ext <;> simp only [corners, V₀, V₁] <;> ring


theorem S1.add {x y : Square K} (hx : S1 O x) (hy : S1 O y) : S1 O (x + y) := by
  constructor
  · intro i
    exact ⟨O.add_mem (hx.integral i).1 (hy.integral i).1,
      O.add_mem (hx.integral i).2 (hy.integral i).2⟩
  · convert O.add_mem hx.v0 hy.v0 using 1
    simp only [V₀, Pi.add_apply, Prod.fst_add]
    ring
  · convert O.add_mem hx.v1 hy.v1 using 1
    simp only [V₁, Pi.add_apply, Prod.fst_add]
    ring
  · convert O.add_mem hx.cross hy.cross using 1
    simp only [Pi.add_apply, Prod.fst_add]
    ring
  · convert O.add_mem hx.h0 hy.h0 using 1
    simp only [Pi.add_apply, Prod.snd_add]
    ring
  · convert O.add_mem hx.h1 hy.h1 using 1
    simp only [Pi.add_apply, Prod.snd_add]
    ring
  · convert O.add_mem hx.matchV hy.matchV using 1
    simp only [V₀, V₁, Pi.add_apply, Prod.fst_add, Prod.snd_add]
    ring

theorem S1.smul {x : Square K} (hx : S1 O x) (c : O) : S1 O (c • x) := by
  have eq (i : Corner) : (c • x) i = (c.val * (x i).1, c.val * (x i).2) := rfl
  constructor
  · intro i
    exact ⟨O.mul_mem c.property (hx.integral i).1, O.mul_mem c.property (hx.integral i).2⟩
  · convert O.mul_mem c.property hx.v0 using 1
    simp only [V₀, eq]
    ring
  · convert O.mul_mem c.property hx.v1 using 1
    simp only [V₁, eq]
    ring
  · convert O.mul_mem c.property hx.cross using 1
    simp only [eq]
    ring
  · convert O.mul_mem c.property hx.h0 using 1
    simp only [eq]
    ring
  · convert O.mul_mem c.property hx.h1 using 1
    simp only [eq]
    ring
  · convert O.mul_mem c.property hx.matchV using 1
    simp only [V₀, V₁, eq]
    ring

/-- The submodule ℒ on a single component of the old regular representation. -/
def lattice (O : Subring K) : Submodule O (Square K) where
  carrier := {x | S1 O x}
  add_mem' := fun hx hy => S1.add hx hy
  smul_mem' := fun c _ hx => S1.smul hx c
  zero_mem' := by
    constructor <;> simp [V₀, V₁]

/-- Multiplication by π on the four copies, using π² = 2u. -/
def piMul (u : K) (x : Square K) : Square K := fun i =>
  (2*u*(x i).2, (x i).1)

theorem S1.piMul {x : Square K} (hx : S1 O x) {u : K} (hu : u ∈ O) :
    S1 O (piMul u x) := by
  have hu2 := O.mul_mem (ofNat_mem O 2) hu
  constructor
  · exact fun i => ⟨O.mul_mem hu2 (hx.integral i).2, (hx.integral i).1⟩
  · convert O.mul_mem hu (O.sub_mem (hx.integral c10).2 (hx.integral c00).2) using 1
    simp only [V₀, Nilsson.Goldfeld.piMul]
    ring
  · convert O.mul_mem hu (O.sub_mem (hx.integral c11).2 (hx.integral c01).2) using 1
    simp only [V₁, Nilsson.Goldfeld.piMul]
    ring
  · convert O.mul_mem hu (O.sub_mem (hx.integral c01).2 (hx.integral c00).2) using 1
    simp only [Nilsson.Goldfeld.piMul]
    ring
  · exact hx.v0
  · exact hx.v1
  · convert O.add_mem (O.mul_mem hu (O.sub_mem hx.h1 hx.h0)) hx.cross using 1
    simp only [V₀, V₁, Nilsson.Goldfeld.piMul]
    ring


/-- Horizontal switch, negating i=1. -/
def horizontal (x : Square K) : Square K
  | c00 => x c00
  | c10 => -x c10
  | c01 => x c01
  | c11 => -x c11

/-- Vertical switch, negating j=1. -/
def vertical (x : Square K) : Square K
  | c00 => x c00
  | c10 => x c10
  | c01 => -x c01
  | c11 => -x c11

theorem S1.horiz {x : Square K} (hx : S1 O x) : S1 O (horizontal x) := by
  constructor
  · intro i
    have hi := hx.integral i
    cases i <;> first | exact hi | exact ⟨O.neg_mem hi.1, O.neg_mem hi.2⟩
  · convert O.sub_mem (O.neg_mem hx.v0) (hx.integral c00).1 using 1
    simp only [V₀, horizontal, Prod.fst_neg]
    ring
  · convert O.sub_mem (O.neg_mem hx.v1) (hx.integral c01).1 using 1
    simp only [V₁, horizontal, Prod.fst_neg]
    ring
  · exact hx.cross
  · convert O.sub_mem (O.neg_mem hx.h0) (hx.integral c00).2 using 1
    simp only [horizontal, Prod.snd_neg]
    ring
  · convert O.sub_mem (O.neg_mem hx.h1) (hx.integral c01).2 using 1
    simp only [horizontal, Prod.snd_neg]
    ring
  · convert O.sub_mem (O.add_mem (O.neg_mem hx.matchV)
      (O.sub_mem (hx.integral c01).2 (hx.integral c00).2)) hx.cross using 1
    simp only [V₀, V₁, horizontal, Prod.fst_neg]
    ring

theorem S1.vert {x : Square K} (hx : S1 O x) : S1 O (vertical x) := by
  constructor
  · intro i
    have hi := hx.integral i
    cases i <;> first | exact hi | exact ⟨O.neg_mem hi.1, O.neg_mem hi.2⟩
  · exact hx.v0
  · convert O.neg_mem hx.v1 using 1
    simp only [V₁, vertical, Prod.fst_neg]
    ring
  · convert O.sub_mem (O.neg_mem hx.cross) (hx.integral c00).1 using 1
    simp only [vertical, Prod.fst_neg]
    ring
  · exact hx.h0
  · convert O.neg_mem hx.h1 using 1
    simp only [vertical, Prod.snd_neg]
    ring
  · convert O.sub_mem hx.matchV (O.add_mem hx.v1 (hx.integral c01).2) using 1
    simp only [V₀, V₁, vertical, Prod.fst_neg, Prod.snd_neg]
    ring

end Nilsson.Goldfeld
end

