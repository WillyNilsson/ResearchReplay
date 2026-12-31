module

public import Nilsson.EffectiveWedge

/-!
# Minimal degree and the two extreme lines in any minimal occurrence

The Lie-theoretic inputs are the Cartan summand containing the two
extreme lines, and the central bidegree shift between equal derived
types. We use both coordinates of that shift.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Effective

open Module

universe u

structure Factor (K : Type u) [Field K] where
  V : Type u
  [group : AddCommGroup V]
  [mod : Module K V]
  d : ℕ
  lines : Lines K V d

namespace Factor

variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]

attribute [local instance] Factor.group Factor.mod

def sp {m j : ℕ} (D : Lines.Standard K V (2*m) m) (hj : j ≤ m) : Factor K :=
  ⟨_,j,D.wedge hj (by omega)⟩

def sl {n p : ℕ} (D : Lines.Standard K V n p)
    (hp : n/2 ≤ p) (hq : n/2+p ≤ n) (j : ℕ) : Factor K :=
  if _h : j ≤ n/2 then ⟨_,j,D.wedge (by omega) (by omega)⟩
  else ⟨_,n-j,D.opposite (by omega) (by omega)⟩

theorem sl_degree {n p : ℕ} (D : Lines.Standard K V n p)
    (hp : n/2 ≤ p) (hq : n/2+p ≤ n) (j : ℕ) :
    (sl D hp hq j).d = min j (n-j) := by
  unfold sl
  split
  · change j = _
    omega
  · change n-j = _
    omega

def tensor (A B : Factor K) : Factor K :=
  ⟨_,A.d+B.d,A.lines.tensor B.lines⟩

def unit (K : Type u) [Field K] : Factor K where
  V := K
  d := 0
  lines := ⟨fun _ _ => LinearMap.id,1,1,one_ne_zero,one_ne_zero,by simp,by simp⟩

def word : List (Factor K) → Factor K
  | [] => unit K
  | A :: l => A.tensor (word l)

theorem word_degree (l : List (Factor K)) : (word l).d = (l.map Factor.d).sum := by
  induction l with
  | nil => rfl
  | cons A l h =>
    change A.d + (word l).d = _
    rw [h,List.map_cons,List.sum_cons]

end Factor

namespace Lines

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {d : ℕ}

/-- The shift is scalar on the Cartan component U. The comparison
map only needs to be injective there. -/
structure Occurrence (X : Lines K V d) (Y : K → K → W →ₗ[K] W) where
  U : Submodule K V
  high : X.high ∈ U
  low : X.low ∈ U
  f : V →ₗ[K] W
  faithful : ∀ x ∈ U, x ≠ 0 → f x ≠ 0
  p : ℤ
  q : ℤ
  shift : ∀ a b : Kˣ, ∀ x ∈ U,
    Y a b (f x) = ((a:K)^p * (b:K)^q) • f (X.act a b x)

def HasType (Y : K → K → W →ₗ[K] W) (x : W) (p q : ℤ) : Prop :=
  ∀ a b : Kˣ, Y a b x = ((a:K)^p * (b:K)^q) • x

variable {X : Lines K V d} {Y : K → K → W →ₗ[K] W} (D : Occurrence X Y)

theorem Occurrence.hol : HasType Y (D.f X.high) (D.p+d) D.q := by
  intro a b
  rw [D.shift a b _ D.high, X.hol, map_smul, smul_smul,
    zpow_add₀ (Units.ne_zero a),zpow_natCast,mul_right_comm]

theorem Occurrence.anti : HasType Y (D.f X.low) D.p (D.q+d) := by
  intro a b
  rw [D.shift a b _ D.low, X.anti, map_smul, smul_smul,
    zpow_add₀ (Units.ne_zero b),zpow_natCast,mul_assoc]

include D in
theorem minimal (b : ℕ)
    (pure : ∀ x : W, x ≠ 0 → ∀ p q, HasType Y x p q → 0 ≤ p ∧ 0 ≤ q ∧ p+q = b) :
    d ≤ b ∧ (b = d → (∃ x : W, x ≠ 0 ∧ HasType Y x d 0) ∧
                        (∃ y : W, y ≠ 0 ∧ HasType Y y 0 d)) := by
  have hh := D.faithful _ D.high X.hi
  have hl := D.faithful _ D.low X.lo
  have hp := pure _ hh _ _ D.hol
  have hq := pure _ hl _ _ D.anti
  refine ⟨by omega,fun he => ?_⟩
  have pz : D.p = 0 := by omega
  have qz : D.q = 0 := by omega
  exact ⟨⟨_,hh,by simpa only [pz,qz,zero_add] using D.hol⟩,
    ⟨_,hl,by simpa only [pz,qz,zero_add] using D.anti⟩⟩

end Lines
end Nilsson.Effective

#print axioms Nilsson.Effective.Factor.sl_degree
#print axioms Nilsson.Effective.Factor.word_degree
#print axioms Nilsson.Effective.Lines.minimal
