import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

/-!
# CycleCurvature: identities of the eightfold block construction

We model matrices on `X × X` as `2 × 2` block matrices whose blocks are
`n × n` matrices over a commutative ring `R` (arbitrary size `n`).
The blockwise transpose of a block matrix `M` is `blockT M`, with
`(blockT M) i j = (M j i)ᵀ`.

Interpretive assumption: the complex structure `J` of the statement is
modelled by the block matrix `!![0, -1; 1, 0]` (this is not fixed by the
excerpt, so it is an explicit modelling choice).
-/

namespace CycleCurvature

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- Blockwise transpose of a `2 × 2` block matrix. -/
def blockT (M : Matrix (Fin 2) (Fin 2) (Matrix n n R)) :
    Matrix (Fin 2) (Fin 2) (Matrix n n R) :=
  Matrix.of fun i j => (M j i)ᵀ

/-- `B̂ = diag(B, -B)`. -/
def Bhat (B : Matrix n n R) : Matrix (Fin 2) (Fin 2) (Matrix n n R) :=
  !![B, 0; 0, -B]

/-- `Ĉ = diag(C, C)`. -/
def Chat (C : Matrix n n R) : Matrix (Fin 2) (Fin 2) (Matrix n n R) :=
  !![C, 0; 0, C]

/-- The source twist `G = [[0, I], [I, 0]]`. -/
def Gm (n : Type*) [Fintype n] [DecidableEq n] (R : Type*) [CommRing R] :
    Matrix (Fin 2) (Fin 2) (Matrix n n R) :=
  !![0, 1; 1, 0]

/-- The complex structure `J = [[0, -I], [I, 0]]` (modelling choice). -/
def Jm (n : Type*) [Fintype n] [DecidableEq n] (R : Type*) [CommRing R] :
    Matrix (Fin 2) (Fin 2) (Matrix n n R) :=
  !![0, -1; 1, 0]

/-- `C' = Ĉ - B̂ G`. -/
def Cprime (B C : Matrix n n R) : Matrix (Fin 2) (Fin 2) (Matrix n n R) :=
  Chat C - Bhat B * Gm n R

/-- The first formula of (9): `B' = H - G Cᵀ + C Gᵀ + G B Gᵀ`. -/
def Bprime9 (H C B G : Matrix (Fin 2) (Fin 2) (Matrix n n R)) :
    Matrix (Fin 2) (Fin 2) (Matrix n n R) :=
  H - G * blockT C + C * blockT G + G * B * blockT G

-- G is an involution.
theorem G_invol : Gm n R * Gm n R = 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [Gm, Matrix.mul_apply, Fin.sum_univ_two]

-- G is symmetric.
theorem G_symm : blockT (Gm n R) = Gm n R := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Gm, blockT]

-- G B̂ G = -B̂.
theorem G_conj_Bhat (B : Matrix n n R) :
    Gm n R * Bhat B * Gm n R = -Bhat B := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [Gm, Bhat, Matrix.mul_apply, Fin.sum_univ_two]

-- G and Ĉ commute.
theorem G_comm_Chat (C : Matrix n n R) :
    Gm n R * Chat C = Chat C * Gm n R := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [Gm, Chat, Matrix.mul_apply, Fin.sum_univ_two]

-- B̂ is skew when B is skew.
omit [Fintype n] [DecidableEq n] in
theorem Bhat_skew (B : Matrix n n R) (hB : Bᵀ = -B) :
    blockT (Bhat B) = -Bhat B := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Bhat, blockT, hB]

-- Ĉ is symmetric when C is symmetric.
omit [Fintype n] [DecidableEq n] in
theorem Chat_symm (C : Matrix n n R) (hC : Cᵀ = C) :
    blockT (Chat C) = Chat C := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Chat, blockT, hC]

-- Explicit form (10): C' = [[C, -B], [B, C]].
theorem Cprime_eq (B C : Matrix n n R) :
    Cprime B C = !![C, -B; B, C] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [Cprime, Chat, Bhat, Gm]

-- C' is symmetric (B skew, C symmetric).
theorem Cprime_symm (B C : Matrix n n R) (hB : Bᵀ = -B) (hC : Cᵀ = C) :
    blockT (Cprime B C) = Cprime B C := by
  rw [Cprime_eq]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [blockT, hB, hC]

-- Second equation of (9): (C')ᵀ = Ĉ + G B̂.
theorem Cprime_trans_eq9 (B C : Matrix n n R) (hB : Bᵀ = -B) (hC : Cᵀ = C) :
    blockT (Cprime B C) = Chat C + Gm n R * Bhat B := by
  rw [Cprime_eq]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [blockT, hB, hC, Chat, Gm, Bhat]

-- Curvature of L_G: G (C')ᵀ - C' G = 2 B̂.
theorem curvature_LG (B C : Matrix n n R) (hB : Bᵀ = -B) (hC : Cᵀ = C) :
    Gm n R * blockT (Cprime B C) - Cprime B C * Gm n R = 2 • Bhat B := by
  rw [Cprime_symm B C hB hC, Cprime_eq, two_smul]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [Gm, Bhat]
  all_goals abel

-- C' commutes with J.
theorem Cprime_comm_J (B C : Matrix n n R) :
    Cprime B C * Jm n R = Jm n R * Cprime B C := by
  rw [Cprime_eq]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [Jm, Matrix.mul_apply, Fin.sum_univ_two]

-- Zero B' from (9) applied to (B̂, Ĉ, B̂) with twist G.
theorem Bprime_zero (B C : Matrix n n R) (hC : Cᵀ = C) :
    Bprime9 (Bhat B) (Chat C) (Bhat B) (Gm n R) = 0 := by
  rw [Bprime9, Chat_symm C hC, G_symm, G_conj_Bhat, G_comm_Chat]
  abel

#print axioms CycleCurvature.G_invol
#print axioms CycleCurvature.G_symm
#print axioms CycleCurvature.G_conj_Bhat
#print axioms CycleCurvature.G_comm_Chat
#print axioms CycleCurvature.Cprime_eq
#print axioms CycleCurvature.Cprime_symm
#print axioms CycleCurvature.Cprime_trans_eq9
#print axioms CycleCurvature.curvature_LG
#print axioms CycleCurvature.Cprime_comm_J
#print axioms CycleCurvature.Bprime_zero

end CycleCurvature
