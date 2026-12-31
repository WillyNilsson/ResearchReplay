module

public import Nilsson.Selmer

/-!
A single tested residual matrix computes the pairing and its next
lift on arbitrary radical vectors. Inputs use row convention as in §6.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Selmer.Data

variable {I G R C : Type*} [LinearOrder I] [Fintype I] [AddCommGroup G]
  [AddCommGroup R] [AddCommGroup C] (S : Data I G R C 2)

def firstBit (i k : I) := (S.M k i : ZMod 2)
def upperBit (i k : I) := (↑(S.M k i / 2) : ZMod 2)

def integral (x : I → ZMod 2) : I → ℤ := fun i => (x i).val

def moment (U : I → I → ℕ) (x y : I → ZMod 2) :=
  ∑ i, ∑ k, (x i).val * U i k * (y k).val

def evaluateMatrix (U : I → I → ZMod 2) (x y : I → ZMod 2) :=
  ∑ i, ∑ k, x i * U i k * y k

omit [Fintype I] in
theorem pair_basis (i k : I) : S.pair (S.u i) (S.u k) = S.bit (S.firstBit i k) := by
  have he := (S.read_column (j := 0) (i := i) (by decide) (S.even _) k).2
  simpa only [initial,pow_zero,Nat.div_one,firstBit] using he

omit [Fintype I] in
theorem pair_double (X Y : G) : S.pair ((2 : ℕ) • X) Y = S.pair X ((2 : ℕ) • Y) := by
  change S.pair.flip Y ((2 : ℕ) • X) = _
  rw [map_nsmul,map_nsmul]
  rfl

theorem pair_first (x y : I → ZMod 2) :
    S.pair (S.base x) (S.base y) = S.bit (evaluateMatrix S.firstBit x y) := by
  change S.pair.flip (S.base y) (S.base x) = _
  rw [S.expand x,map_sum]
  simp only [map_nsmul,AddMonoidHom.flip_apply,S.expand y]
  simp only [map_nsmul,map_sum,Finset.smul_sum,S.pair_basis,evaluateMatrix]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  rw [← map_nsmul,← map_nsmul,nsmul_eq_mul,nsmul_eq_mul,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,mul_comm (y k),mul_assoc]

theorem radical_iff (x : I → ZMod 2) :
    (∀ y, evaluateMatrix S.firstBit x y = 0) ↔ ∃ X, (2 : ℕ) • X = S.base x := by
  constructor
  · intro h
    apply S.orthogonal
    intro z hz
    obtain ⟨y,rfl⟩ := S.spans z hz
    rw [pair_first,h,map_zero]
  rintro ⟨X,hX⟩ y
  apply S.faithful
  rw [← pair_first,← hX,pair_double,S.killed,map_zero,map_zero]

omit [Fintype I] in
theorem half_level (x : I → ZMod 2) (X : G) (hx : (2 : ℕ) • X = S.base x) :
    Level S.A 1 (integral x) := by
  have he : S.cls 0 (integral x) = S.base x := by
    rw [S.first]
    simp [integral]
  refine S.lift_fixed (j := 0) (by decide) (S.even _) ⟨X,hx.trans he.symm⟩ ?_
  rw [he,pow_one,S.killed]

omit [Fintype I] in
theorem pair_second_fixed (x y : I → ZMod 2) (X Y : G)
    (hx : (2 : ℕ) • X = S.base x) (hy : (2 : ℕ) • Y = S.base y) :
    S.pair X (S.base y) = S.pair (S.cls 1 (integral x)) (S.base y) := by
  have he : S.cls 0 (integral x) = S.base x := by
    rw [S.first]
    simp [integral]
  rw [← hy,← pair_double,← pair_double,
    hx,S.reduce 0 (by decide) _ (S.half_level x X hx),he]

end Nilsson.Selmer.Data
