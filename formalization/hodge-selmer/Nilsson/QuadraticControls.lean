module

public import Nilsson.QuadraticBias
public import Nilsson.Realization

/-!
At depth two the analytic tensor theorem is unnecessary. The exact
mixed identity on the controls suffices. No degree or extension
assumption is needed outside that subspace.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian

open Selmer Digits Module Obstruction Weighted
open scoped Classical
attribute [local instance] Fiber.g Fiber.r Fiber.c Fiber.a

variable {J : Type} [Fintype J] [DecidableEq J] {I : J → Type} [∀ t, LinearOrder (I t)]
  [∀ t, Fintype (I t)]

theorem quadratic_controls (P : ∀ t, Plan (I t) (0+2)) :
    ∃ n : ℕ, ∀ (W : J → Type) [∀ t, AddCommGroup (W t)] [∀ t, Module F (W t)]
      [∀ t, Fintype (W t)], (∀ t, n ≤ finrank F (W t)) →
      ∀ b : Output W, (∀ t A B, b t A B = b t B A) → (∀ t A, b t A A = (A t).val) →
      ∃ ω : Sample I W, ∀ Y : ↥(allowed I W (fun t => (ω t).val)) → ∀ t, Fiber (I t) (0+2),
      let M (p : Entries P) (x) := (Y x p.1).S.M p.2.val.1 p.2.val.2
      let g (x) (p : Entries P) := (↑(M p x / 2) : F)
      (∀ p x, 2 ∣ M p x) →
      (∀ (p : Entries P) x y, g (x+y) p - g x p - (g y p - g 0 p) =
          b p.1 x.val y.val ((ω p.1).val p.2.val.1) ((ω p.1).val p.2.val.2)) →
      (∀ x t i k, k < i → (P t).d i = 0 →
        (Y x t).S.M k i ≡ (P t).entry k i [MOD 2]) →
      ∃ x, ∀ t, (P t).success (Y x t) := by
  let r := 2 * Fintype.card (Entries P)
  obtain ⟨n,hn⟩ := exists_good I r
  refine ⟨n,?_⟩
  intro W _ _ _ dim b hs hd
  obtain ⟨ω,hω⟩ := hn W dim b hs hd
  refine ⟨ω,?_⟩
  intro Y M g even mix first
  let v : ∀ t, I t → W t := fun t => (ω t).val
  let U := allowed I W v
  let A (p : Entries P) := cut
    (crossEval (b p.1) (v p.1 p.2.val.1) (v p.1 p.2.val.2)) U
  have hr (a : Entries P → F) (ha : a ≠ 0) : r < rk (∑ i, a i • A i) :=
    transfer_rank I W b v r hω (upper P) A (LinearMap.id : U →ₗ[F] U)
      (fun _ _ _ => rfl) a ha
  let z (p : Entries P) := (↑((P p.1).entry p.2.val.1 p.2.val.2 / 2) : F)
  let _ : Fintype ↥U := Fintype.ofEquiv _ (Module.finBasis F U).equivFun.symm.toEquiv
  obtain ⟨x,hx⟩ := quadratic_surjective g A mix (fun a ha => (hr a ha).le) z
  refine ⟨x,?_⟩
  intro t
  apply Plan.sufficient_divided (L := 0) (P t) (Y x t) (first x t)
  intro p
  let k := p.val.1
  let i := p.val.2
  have he : 2 ∣ (Y x t).S.M k i := even ⟨t,p⟩ x
  have h : (↑((Y x t).S.M k i / 2) : ZMod 2) = ↑((P t).entry k i / 2) := congrFun hx ⟨t,p⟩
  rw [ZMod.natCast_eq_natCast_iff,Nat.ModEq] at h
  change (Y x t).S.M k i ≡ 2 * ((P t).entry k i / 2) [MOD 4]
  unfold Nat.ModEq
  omega

end Nilsson.Hessian
