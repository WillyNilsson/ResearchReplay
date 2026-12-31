module

public import Nilsson.Resample
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
The common list of h first switches in §7.2. The ambient relaxed
space may be larger than the direct sum of the ordinary spaces.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian
open Obstruction Module LinearMap
open scoped Classical

variable {J : Type} [DecidableEq J] {I W : J → Type} [∀ t, AddCommGroup (W t)]
  [∀ t, Module F (W t)] {R S : Type} [AddCommGroup R] [Module F R] {h : ℕ}

def onTwist (e : (∀ t, W t) →ₗ[F] R) (t : J) (g : R →ₗ[F] F) : W t →ₗ[F] F :=
  g.comp (e.comp (LinearMap.single F W t))

/-- The selected list has full rank on every twist and the retained
vectors on each twist are exactly the span of its chosen sample. -/
structure Across (ω : Sample I W) (e : (∀ t, W t) →ₗ[F] R)
    (g : Fin h → R →ₗ[F] F) : Prop where
  onto : ∀ t (a : Fin h → F), ∃ x, ∀ i, onTwist e t (g i) x = a i
  keep : ∀ t (x : W t), (∀ i, onTwist e t (g i) x = 0) ↔
    x ∈ Submodule.span F (Set.range (ω t).val)

/-- For a single twist choose coordinates on the quotient by the
prescribed tuple. The codimension is the common number of cuts. -/
theorem quotient_rows {D V : Type} [Fintype D] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (v : D → V) (hv : LinearIndependent F v)
    (hd : finrank F V = Fintype.card D + h) :
    ∃ L : V →ₗ[F] (Fin h → F), Function.Surjective L ∧
      ∀ x, L x = 0 ↔ x ∈ Submodule.span F (Set.range v) := by
  let U := Submodule.span F (Set.range v)
  have hc : finrank F U = Fintype.card D := finrank_span_eq_card hv
  have he : finrank F (V ⧸ U) = finrank F (Fin h → F) := by
    have hh := U.finrank_quotient_add_finrank
    rw [finrank_pi, Fintype.card_fin]
    omega
  obtain ⟨E⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq he
  refine ⟨E.toLinearMap.comp U.mkQ, E.surjective.comp U.mkQ_surjective, fun x => ?_⟩
  rw [← LinearMap.mem_ker, ker_comp_of_ker_eq_bot _ E.ker, Submodule.ker_mkQ]

/-- Combine the quotient coordinates by index and extend to the common
relaxed space. The splitting is chosen from the direct-sum hypothesis. -/
theorem common_rows [Fintype J] [∀ t, Fintype (I t)] [∀ t, FiniteDimensional F (W t)]
    (ω : Sample I W) (e : (∀ t, W t) →ₗ[F] R) (he : Function.Injective e)
    (dim : ∀ t, finrank F (W t) = Fintype.card (I t) + h) :
    ∃ g : Fin h → R →ₗ[F] F, Across ω e g := by
  choose L onto keep using fun t => quotient_rows (ω t).val (ω t).property (dim t)
  obtain ⟨r, hr⟩ := e.exists_leftInverse_of_injective (ker_eq_bot.mpr he)
  let H : (∀ t, W t) →ₗ[F] (Fin h → F) := ∑ t, (L t).comp (LinearMap.proj t)
  let g : Fin h → R →ₗ[F] F := fun i => (LinearMap.proj i).comp (H.comp r)
  have eval (t : J) (x : W t) (i : Fin h) : onTwist e t (g i) x = L t x i := by
    have re (v : ∀ t, W t) : r (e v) = v := DFunLike.congr_fun hr v
    change H (r (e (LinearMap.single F W t x))) i = _
    rw [re]
    unfold H
    rw [LinearMap.sum_apply, Finset.sum_eq_single t]
    · simp
    · intro k _ hkt
      simp [hkt]
    · simp
  refine ⟨g, ⟨?_,?_⟩⟩
  · intro t a
    obtain ⟨x,hx⟩ := onto t a
    exact ⟨x, fun i => (eval _ _ _).trans (congrFun hx i)⟩
  · intro t x
    simp only [eval]
    exact (funext_iff.symm.trans (keep t x))

namespace Across

variable {ω : Sample I W} {e : (∀ t, W t) →ₗ[F] R} {g : Fin h → R →ₗ[F] F}
    (H : Across ω e g)
include H

theorem independent (t : J) : LinearIndependent F (fun i => onTwist e t (g i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  obtain ⟨x,hx⟩ := H.onto t (Pi.single i 1)
  have h0 := DFunLike.congr_fun ha x
  simpa [LinearMap.sum_apply, LinearMap.smul_apply, hx, Pi.single_apply] using h0

/-- At every step the next evaluation is nonzero even on the
simultaneous kernels of all the other evaluations. -/
theorem nonzero_after_others (t : J) (i : Fin h) :
    ∃ x, onTwist e t (g i) x = 1 ∧ ∀ j, j ≠ i → onTwist e t (g j) x = 0 := by
  obtain ⟨x,hx⟩ := H.onto t (Pi.single i 1)
  exact ⟨x, by simp [hx], fun j hj => by simp [hx, hj]⟩

omit H in
def partialRows (e : (∀ t, W t) →ₗ[F] R) (g : Fin h → R →ₗ[F] F)
    (t : J) (s : Finset (Fin h)) : W t →ₗ[F] (↥s → F) :=
  LinearMap.pi fun i => onTwist e t (g i.val)

theorem partial_dimension (t : J) [FiniteDimensional F (W t)] (s : Finset (Fin h)) :
    finrank F (ker (partialRows e g t s)) + s.card = finrank F (W t) := by
  have onto : Function.Surjective (partialRows e g t s) := by
    intro a
    obtain ⟨x,hx⟩ := H.onto t (fun i => if h : i ∈ s then a ⟨i,h⟩ else 0)
    refine ⟨x, ?_⟩
    funext i
    change onTwist e t (g i.val) x = a i
    simp [hx]
  have hdim := (partialRows e g t s).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr onto, finrank_top, finrank_pi, Fintype.card_coe] at hdim
  exact (Nat.add_comm _ _).trans hdim

/-- One available prime per nonzero functional is enough. All selected
functionals are distinct by independence on any one twist. -/
theorem primes [Nonempty J] (eval : S → R →ₗ[F] F)
    (available : ∀ a : R →ₗ[F] F, a ≠ 0 → ∃ p, eval p = a) :
    ∃ p : Fin h ↪ S, ∀ i, eval (p i) = g i := by
  obtain ⟨t⟩ := ‹Nonempty J›
  have hn (i : Fin h) : g i ≠ 0 := by
    obtain ⟨x,hx,_⟩ := H.nonzero_after_others t i
    intro he
    simp [he, onTwist] at hx
  choose p hp using fun i => available (g i) (hn i)
  have hi : Function.Injective p := by
    intro i j hij
    apply (H.independent t).injective
    dsimp only
    rw [← hp, ← hp, hij]
  exact ⟨⟨p,hi⟩,hp⟩

end Across
end Nilsson.Hessian
