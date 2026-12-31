import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# SevenSupport: algebraic properties of the isotypic projector `p = ∑_{v ∈ J} p_{χ_v}`

This file covers only the purely algebraic part of the construction in the
manuscript. No Galois descent, Hodge theory or geometry is involved.

* The characters are indexed by an additive group `G`.
* The orthogonal isotypic projectors are `p : G → A`, where `A` is a ring,
  for example `Module.End K M`. They satisfy `p s * p t = δ_{s,t} p s`.
* The set `J` is a finite set closed under inversion `s ↦ -s`.
* Adjointness `p_s^* = p_{-s}` is modelled in two ways. The first uses an
  additive "adjoint" map on `A`. The second uses a bilinear pairing `B`
  (Poincaré duality) with `B (p s x) y = B x (p (-s) y)`.

The finite order of the characters is not needed for these algebraic
statements.
-/

namespace SevenSupport

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The projector onto the union of the isotypic pieces indexed by `J`. -/
def proj {A : Type*} [Ring A] (J : Finset G) (p : G → A) : A := ∑ s ∈ J, p s

omit [DecidableEq G] in
/-- Reindexing a finite sum over a set closed under negation. -/
theorem sum_neg_reindex {β : Type*} [AddCommMonoid β] (J : Finset G)
    (hJ : ∀ s ∈ J, -s ∈ J) (f : G → β) :
    ∑ s ∈ J, f (-s) = ∑ s ∈ J, f s :=
  Finset.sum_nbij' (fun s => -s) (fun s => -s)
    (fun s hs => hJ s hs) (fun s hs => hJ s hs)
    (fun s _ => neg_neg s) (fun s _ => neg_neg s) (fun _ _ => rfl)

omit [AddCommGroup G] in
-- Scope: a finite sum of orthogonal idempotents is idempotent.
theorem proj_idem {A : Type*} [Ring A] (J : Finset G) (p : G → A)
    (horth : ∀ s t, p s * p t = if s = t then p s else 0) :
    proj J p * proj J p = proj J p := by
  unfold proj
  rw [Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have h' : ∀ t ∈ J, p s * p t = if s = t then p t else 0 := by
    intro t _
    rw [horth]
    split_ifs with h
    · rw [h]
    · rfl
  rw [Finset.sum_congr rfl h', Finset.sum_ite_eq]
  simp [hs]

omit [DecidableEq G] in
-- Scope: if an additive adjoint satisfies p_s^* = p_{-s} and J = -J, then p^* = p.
theorem proj_star_self {A : Type*} [Ring A] (J : Finset G) (p : G → A)
    (hJ : ∀ s ∈ J, -s ∈ J) (adj : A →+ A) (hadj : ∀ s, adj (p s) = p (-s)) :
    adj (proj J p) = proj J p := by
  unfold proj
  rw [map_sum]
  rw [Finset.sum_congr rfl (fun s _ => hadj s)]
  exact sum_neg_reindex J hJ p

omit [DecidableEq G] in
-- Scope: self-adjointness for a bilinear pairing (Poincaré duality form).
theorem proj_pairing_self_adjoint {K M : Type*} [CommRing K] [AddCommGroup M]
    [Module K M] (J : Finset G) (p : G → Module.End K M)
    (hJ : ∀ s ∈ J, -s ∈ J) (B : M →ₗ[K] M →ₗ[K] K)
    (hadj : ∀ s x y, B (p s x) y = B x (p (-s) y)) (x y : M) :
    B (proj J p x) y = B x (proj J p y) := by
  unfold proj
  calc B ((∑ s ∈ J, p s) x) y = ∑ s ∈ J, B (p s x) y := by
        simp only [LinearMap.sum_apply, map_sum]
    _ = ∑ s ∈ J, B x (p (-s) y) := Finset.sum_congr rfl (fun s _ => hadj s x y)
    _ = B x ((∑ s ∈ J, p (-s)) y) := by
        simp only [LinearMap.sum_apply, map_sum]
    _ = B x ((∑ s ∈ J, p s) y) := by rw [sum_neg_reindex J hJ p]

omit [AddCommGroup G] in
-- Scope: the complementary projection kills the projector (both orders).
theorem compl_mul_proj {A : Type*} [Ring A] (J : Finset G) (p : G → A)
    (horth : ∀ s t, p s * p t = if s = t then p s else 0) :
    (1 - proj J p) * proj J p = 0 ∧ proj J p * (1 - proj J p) = 0 := by
  constructor
  · rw [sub_mul, one_mul, proj_idem J p horth, sub_self]
  · rw [mul_sub, mul_one, proj_idem J p horth, sub_self]

omit [AddCommGroup G] in
-- Scope: on a module, the image of p is fixed by p and killed by 1 - p.
theorem image_fixed_and_killed {K M : Type*} [CommRing K] [AddCommGroup M]
    [Module K M] (J : Finset G) (p : G → Module.End K M)
    (horth : ∀ s t, p s * p t = if s = t then p s else 0) :
    ∀ y ∈ LinearMap.range (proj J p),
      proj J p y = y ∧ (1 - proj J p) y = 0 := by
  intro y hy
  obtain ⟨x, rfl⟩ := hy
  have hfix : proj J p (proj J p x) = proj J p x :=
    LinearMap.congr_fun (proj_idem J p horth) x
  refine ⟨hfix, ?_⟩
  rw [LinearMap.sub_apply, hfix]
  exact sub_self _

end SevenSupport

#print axioms SevenSupport.proj_idem
#print axioms SevenSupport.proj_star_self
#print axioms SevenSupport.proj_pairing_self_adjoint
#print axioms SevenSupport.compl_mul_proj
#print axioms SevenSupport.image_fixed_and_killed
