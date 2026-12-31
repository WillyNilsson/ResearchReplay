module

public import Nilsson.HodgeMixBridge

/-!
# Detecting the numerical radical of a projective algebra

The projective pairing is triangular relative to the opposite order on
the second set of powers. Descending in the first exponent determines
the entire numerical kernel. Surjectivity of the projective expansion
then gives the quotient as s+1 copies of the numerical base.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Hodge.Mixed

open Finset LinearMap

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

/-- Numerical radical in the entire rational cycle algebra. -/
def radical (tr : R →+ ℚ) : Submodule ℚ R where
  carrier := {x | ∀ a, tr (x*a) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy a
    rw [add_mul, map_add, hx a, hy a, add_zero]
  smul_mem' := by
    intro t x hx a
    rw [smul_mul_assoc, map_rat_smul, hx a, smul_zero]

/-- The diagonal coefficient and the projection formula. The degree
includes any cover used to make the auxiliary line class integral. -/
structure ProjectivePairing (tr : R →+ ℚ) (τ : S →+ ℚ) (s : ℕ) where
  pull : R →+* S
  u : S
  degree : ℚ
  pos : 0 < degree
  coefficient : ∀ j ≤ s, ∀ b, τ (u^j * pull b) = if j=s then degree * tr b else 0
  projection : ∀ y, ∃ a, ∀ x, τ (pull x * y) = degree * tr (x*a)

namespace ProjectivePairing

variable {tr : R →+ ℚ} {τ : S →+ ℚ} {s : ℕ} (p : ProjectivePairing tr τ s)

def expansion : (Fin (s+1) → R) →ₗ[ℚ] S where
  toFun x := ∑ j, p.u^j.val * p.pull (x j)
  map_add' x y := by simp only [Pi.add_apply, map_add, mul_add, sum_add_distrib]
  map_smul' t x := by
    simp only [RingHom.id_apply, Pi.smul_apply, map_rat_smul p.pull, mul_smul_comm, smul_sum]

omit [Algebra ℚ S] in
theorem trivial_term (a : R) (ha : a ∈ radical tr) (n : ℕ) (y : S) :
    τ (p.u^n * p.pull a * y) = 0 := by
  obtain ⟨b,hb⟩ := p.projection (p.u^n*y)
  rw [mul_comm (p.u^n), mul_assoc, hb, ha b, mul_zero]

/-- Recover vanishing of one coefficient using the complementary power.
All higher coefficients have already been shown to vanish numerically. -/
theorem recover (x : Fin (s+1) → R) (hx : p.expansion x ∈ radical τ)
    (j : Fin (s+1)) (h : ∀ k : Fin (s+1), j.val < k.val → x k ∈ radical tr) :
    x j ∈ radical tr := by
  intro b
  have he := hx (p.u^(s-j.val) * p.pull b)
  change τ ((∑ k, p.u^k.val * p.pull (x k)) * (p.u^(s-j.val) * p.pull b)) = 0 at he
  have hprod (k : Fin (s+1)) : p.u^k.val * p.pull (x k) * (p.u^(s-j.val) * p.pull b) =
      p.u^(k.val+(s-j.val)) * p.pull (x k * b) := by
    rw [map_mul, pow_add]
    ring
  have hj : j.val + (s-j.val) = s := by omega
  rw [sum_mul, map_sum, sum_eq_single_of_mem j (mem_univ j)] at he
  · rw [hprod j, hj, p.coefficient s le_rfl, ite_eq_left rfl] at he
    exact (mul_eq_zero.mp he).resolve_left p.pos.ne'
  intro k _ hkj
  have hk : k.val ≠ j.val := fun h => hkj (Fin.ext h)
  rcases lt_or_gt_of_ne hk with hl | hg
  · rw [hprod, p.coefficient _ (by omega), ite_eq_right (by omega)]
  exact p.trivial_term _ (h k hg) _ _

theorem radical_iff (x : Fin (s+1) → R) :
    p.expansion x ∈ radical τ ↔ ∀ j, x j ∈ radical tr := by
  constructor
  · intro hx
    have H (d : ℕ) : ∀ j : Fin (s+1), s-j.val = d → x j ∈ radical tr := by
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro j hj
        exact p.recover x hx j fun k h => ih (s-k.val) (by omega) k rfl
    exact fun j => H _ j rfl
  · intro hx y
    change τ ((∑ k, p.u^k.val * p.pull (x k)) * y) = 0
    rw [sum_mul, map_sum]
    exact sum_eq_zero fun j _ => p.trivial_term _ (hx j) _ _

def classes (tr : R →+ ℚ) (s : ℕ) :
    (Fin (s+1) → R) →ₗ[ℚ] (Fin (s+1) → R ⧸ radical tr) :=
  LinearMap.pi fun j => (radical tr).mkQ.comp (LinearMap.proj j)

theorem classes_surjective (tr : R →+ ℚ) (s : ℕ) : Function.Surjective (classes tr s) := by
  intro x
  choose a ha using fun j => (radical tr).mkQ_surjective (x j)
  exact ⟨a, funext ha⟩

def toQuotient : (Fin (s+1) → R) →ₗ[ℚ] (S ⧸ radical τ) :=
  (radical τ).mkQ.comp p.expansion

theorem ker_classes : LinearMap.ker (classes tr s) = LinearMap.ker p.toQuotient := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  change classes tr s x = 0 ↔ (radical τ).mkQ (p.expansion x) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, p.radical_iff]
  exact ⟨fun h j => (Submodule.Quotient.mk_eq_zero _).mp (congrFun h j),
    fun h => funext fun j => (Submodule.Quotient.mk_eq_zero _).mpr (h j)⟩

def quotientEquiv (h : Function.Surjective p.expansion) :
    (Fin (s+1) → R ⧸ radical tr) ≃ₗ[ℚ] (S ⧸ radical τ) :=
  ((classes tr s).quotKerEquivOfSurjective (classes_surjective tr s)).symm.trans
    ((Submodule.quotEquivOfEq _ _ p.ker_classes).trans
      (p.toQuotient.quotKerEquivOfSurjective ((radical τ).mkQ_surjective.comp h)))

theorem quotientEquiv_classes (h : Function.Surjective p.expansion) (x : Fin (s+1) → R) :
    p.quotientEquiv h (classes tr s x) = (radical τ).mkQ (p.expansion x) := by
  rw [quotientEquiv, LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply,
    LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  rfl

end ProjectivePairing
end Nilsson.Hodge.Mixed

#print axioms Nilsson.Hodge.Mixed.ProjectivePairing.radical_iff
#print axioms Nilsson.Hodge.Mixed.ProjectivePairing.quotientEquiv_classes
