module

public import Nilsson.KugaCircles
public import Nilsson.KugaHalf

/-! The ordinary quadratic-space circle is specified without Clifford
algebras, by its planar action and the pointwise fixed complement. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module LinearMap

variable {K T : Type*} [Field K] [AddCommGroup T] [Module K T]
    (Q : QuadraticForm K T)

local notation "C" => CliffordAlgebra Q

variable (E : Plane Q) (t : Circle K)
variable (g f : T ≃ₗ[K] T)

structure Turns : Prop where
  first : g E.e = t.c • E.e - t.s • E.f
  second : g E.f = t.s • E.e + t.c • E.f
  fixed : ∀ x, Q.polarBilin E.e x = 0 → Q.polarBilin E.f x = 0 → g x = x

variable [CharZero K]

def remainder (x : T) : T :=
  x - (Q.polarBilin E.e x / 2) • E.e - (Q.polarBilin E.f x / 2) • E.f

theorem remainder_e (x : T) : Q.polarBilin E.e (remainder Q E x) = 0 := by
  rw [remainder,map_sub,map_sub,map_smul,map_smul,E.ef,norm_two Q E.ee,
    smul_zero,sub_zero,smul_eq_mul,div_mul_cancel₀ _ two_ne_zero,sub_self]

theorem remainder_f (x : T) : Q.polarBilin E.f (remainder Q E x) = 0 := by
  have hf : Q.polarBilin E.f E.e = Q.polarBilin E.e E.f := (polar_symm Q).eq E.f E.e
  rw [remainder,map_sub,map_sub,map_smul,map_smul,hf,E.ef,norm_two Q E.ff,
    smul_zero,sub_zero,smul_eq_mul,div_mul_cancel₀ _ two_ne_zero,sub_self]

theorem Turns.unique (hg : Turns Q E t g) (hf : Turns Q E t f) : g = f := by
  ext x
  have h := (hg.fixed _ (remainder_e Q E x) (remainder_f Q E x)).trans
    (hf.fixed _ (remainder_e Q E x) (remainder_f Q E x)).symm
  simp only [remainder,map_sub,map_smul,hg.first,hg.second,hf.first,hf.second,
    sub_left_inj] at h
  exact h

variable [FiniteDimensional K T] (hn : Regular Q)

theorem rotation_turns : Turns Q E (doubleAngle t) (rotation Q E t hn) :=
  ⟨rotation_e Q E t hn,rotation_f Q E t hn,rotation_perp Q E t hn⟩

variable (B : Set (Plane Q))

def ordinary : Set (T ≃ₗ[K] T) := {u | ∃ E ∈ B, ∃ t : Circle K, Turns Q E t u}

theorem rotation_eq (hsq : ∀ a : K, IsSquare a) :
    rotations Q hn B = ordinary Q B := by
  ext u
  constructor
  · rintro ⟨E,hE,t,rfl⟩
    exact ⟨E,hE,doubleAngle t,rotation_turns Q E t hn⟩
  · rintro ⟨E,hE,t,ht⟩
    obtain ⟨r,rfl⟩ := half_angle hsq t
    exact ⟨E,hE,r,Turns.unique Q E _ _ u (rotation_turns Q E r hn) ht⟩

end Nilsson.Kuga

