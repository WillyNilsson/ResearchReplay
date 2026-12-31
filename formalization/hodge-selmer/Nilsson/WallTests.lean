module

public import Nilsson.WallDegree
import Mathlib.Tactic.Ring

/-! Pair the extra vector and the r+1 standard vectors with every
projective-bundle test, allowing a general coefficient on the base. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wall.Bundle

variable {K R A : Type*} [Field K] [CommRing R] [CommRing A]
    [Algebra K R] [Algebra K A] {l k r : ℕ} (B : Bundle K R A l k r)

def testDegree (t : K) (b : Fin (r+1)) (z : R) : A →ₗ[K] K :=
  B.degree.comp (LinearMap.mulLeft K (B.op t^(l+k) * B.test b.val z))

theorem testDegree_eval (t : K) (b : Fin (r+1)) (z : R) (a : ℕ) (y : R) :
    B.testDegree t b z (B.test a y) = B.term t (z*y) (k+(b.val+a)) -
      (if r ≤ b.val+a then B.term t (z*y*B.γ) (b.val+a-r) else 0) := by
  change B.degree (B.op t^(l+k) * B.test b.val z * B.test a y) = _
  rw [mul_assoc,B.test_mul,B.degree_test]

def vertical (b : Fin (r+1)) (z : R) := B.tr (B.H^(k+r+b.val) * z)

theorem ordinary (t : K) (b a : Fin (r+1)) (z : R) :
    B.term t (z*B.H^(r-a.val)) (k+(b.val+a.val)) =
    (((l+k).choose (k+b.val+a.val) : K) * t^(k+b.val+a.val)) * B.vertical b z := by
  rw [term,vertical,← Nat.add_assoc,mul_comm z,← mul_assoc,← pow_add,
    show k+b.val+a.val+(r-a.val) = k+r+b.val by omega]

theorem correction (t : K) (b a : Fin (r+1)) (z : R) :
    (if r ≤ b.val+a.val then B.term t (z*B.H^(r-a.val)*B.γ) (b.val+a.val-r) else 0) =
      if b = 0 ∧ a = Fin.last r then B.tr (z*B.γ) else 0 := by
  by_cases hh : b = 0 ∧ a = Fin.last r
  · rcases hh with ⟨rfl,rfl⟩
    simp [term]
  rw [ite_eq_right hh]
  split
  next h =>
    have hb : 0 < b.val := by
      by_contra! h0
      exact hh ⟨Fin.ext (show b.val = 0 by omega),Fin.ext (show a.val = r by omega)⟩
    have hz : B.H^(b.val+a.val-r) * (z * B.H^(r-a.val) * B.γ) = 0 := by
      rw [mul_comm z,← mul_assoc,← mul_assoc,← pow_add,
        show b.val+a.val-r+(r-a.val) = b.val by omega,mul_right_comm,B.kill hb,zero_mul]
    rw [term,hz,map_zero,mul_zero]
  rfl

theorem on_vector (t : K) (b a : Fin (r+1)) (z : R) :
    B.testDegree t b z (B.vector a) =
      (((l+k).choose (k+b.val+a.val) : K) * t^(k+b.val+a.val)) * B.vertical b z -
      (if b = 0 ∧ a = Fin.last r then B.tr (z*B.γ) else 0) := by
  rw [vector,B.testDegree_eval,B.ordinary,B.correction]

theorem on_x (t : K) (b : Fin (r+1)) (z : R) :
    B.testDegree t b z (B.pull B.x) =
      (if b = 0 then ((l+k).choose k : K) * t^k * B.tr (z*B.γ) else 0) -
      (if b = Fin.last r then B.tr (z*B.x*B.γ) else 0) := by
  rw [show B.pull B.x = B.test 0 B.x by simp [test],B.testDegree_eval,Nat.add_zero]
  congr 1
  · rw [term,pow_add B.H,show B.H^k * B.H^b.val * (z * B.x) =
        z * (B.H^b.val * (B.H^k * B.x)) by ac_rfl,B.raise]
    split
    next h => subst b; simp
    next h =>
      have hh : 0 < b.val := Nat.pos_of_ne_zero (fun he => h (Fin.ext he))
      simp [B.kill hh]
  by_cases h : b = Fin.last r
  · subst b
    simp [term]
  have hb : b.val < r := by
    by_contra! hn
    exact h (Fin.ext (by simp; omega))
  rw [ite_eq_right h,ite_eq_right (not_le.mpr hb)]

end Nilsson.Wall.Bundle
