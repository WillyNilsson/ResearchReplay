module

public import Nilsson.Realization
public import Nilsson.EliminatedEntry
import all Nilsson.Selmer

/-!
Applying the joint prescription to the actual mixed obstructions of a
family of signed elimination problems. Only the starting first pairing
is prescribed. No weighted expansion, mixed derivative or rank is assumed.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian
open Obstruction Weighted Selmer Digits Module
open scoped fwdDiff Classical

attribute [local instance] Fiber.g Fiber.r Fiber.c Fiber.a
  Rows.finite Source.uGroup Source.zGroup Source.uModule Source.zModule
  Frame.uGroup Frame.zGroup Frame.uModule Frame.zModule
  EntryData.xGroup EntryData.yGroup

section First
variable {I : Type} [LinearOrder I] [Fintype I] {q : ℕ}

/-- The starting upper triangle modulo two gives a lift at four in
each intended radical column by alternation, sorting and duality. -/
theorem first_lift (P : Plan I (q+2)) (Y : Fiber I (q+2))
    (h : ∀ i k, k < i → Y.S.M k i ≡ P.entry k i [MOD 2])
    (i : I) (hi : 0 < P.d i) : Level Y.S.A 1 (Data.e i) := by
  have above (a b : I) (hab : a < b) (hb : 0 < P.d b) : Y.S.pair (Y.S.u b) (Y.S.u a) = 0 := by
    have e : 2 ∣ P.entry a b := by
      unfold Plan.entry
      split
      · exact dvd_pow_self 2 hb.ne'
      · exact dvd_zero _
    rw [← Y.S.initial b, Y.S.zero_iff (show 0 < q+2 by omega) (Y.S.even _) a]
    exact ((h b a hab).dvd_iff (dvd_refl _)).mpr e
  apply Y.S.next (show 0 < q+2 by omega) (Y.S.even _)
  intro k
  rw [Y.S.initial]
  rcases lt_trichotomy k i with hki | rfl | hik
  · exact above k i hki hi
  · exact Y.S.alt _
  · have hs := Y.S.alt (Y.S.u i + Y.S.u k)
    simpa only [map_add, AddMonoidHom.add_apply, Y.S.alt,
      above i k hik (hi.trans_le (P.sorted hik.le)), zero_add, add_zero] using hs

end First

section Entry

variable {C W : Type} [AddCommGroup C] [Module F C] [AddCommGroup W] [Module F W]
  {Q : Source C W} {T : Switch Q.frame} {n : ℕ} {B B' : Type} {x y : W} {m : Bits B → ℕ}
  (P : EntryData Q T n B y x m)

/-- Restrict to a linear subfamily. In particular there is no need
for the permitted directions to exhaust the original bit space. -/
def EntryData.restrict (f : Bits B' →ₗ[F] Bits B) :
    EntryData Q T n B' y x (fun s => m (f s)) where
  X := P.X
  Y := P.Y
  modX := P.modX
  modY := P.modY
  even := P.even
  cancel := P.cancel
  op s := P.op (f s)
  lift s := P.lift (f s)
  τ := P.τ
  test := P.test
  kill := P.kill
  same := P.same
  reduce_op := by simp only [map_zero]; exact P.reduce_op
  reduce_test := P.reduce_test
  output s := P.output (f s)
  V := P.V
  inv := P.inv
  fixed s := by rw [map_zero]; exact P.fixed (f s)
  left := by simp only [map_zero]; exact P.left
  eliminated s := P.eliminated (f s)
  split := P.split
  reduce_inv := P.reduce_inv
  projection := P.projection
  base := by rw [map_zero]; exact P.base
  σ j := (P.σ j).comp f
  H := P.H
  signed s := by simp only [map_zero, LinearMap.comp_apply]; exact P.signed (f s)
  reduce_H := P.reduce_H

theorem restrict_lifts {G : Type} [AddCommGroup G] (f : Bits B' →ₗ[F] Bits B) (a : G)
    (link : ∃ ι : G →+ P.Y, ι a = P.residual 0)
    (ha : ∃ z, a = (4 : ℕ) • z) : (P.restrict f).Lifts := by
  obtain ⟨ι,hi⟩ := link
  obtain ⟨z,hz⟩ := ha
  refine ⟨0,ι z,?_⟩
  change P.op (f 0) (P.lift (f 0) + (2 : ℕ) • (0 : P.X)) = _
  rw [smul_zero, add_zero, map_zero]
  change P.residual 0 = _
  rw [← hi, hz, map_nsmul]
  rfl

end Entry

variable {J : Type} [Fintype J] [DecidableEq J] {I : J → Type} [∀ t, LinearOrder (I t)]
  [∀ t, Fintype (I t)] {L : ℕ} {W : J → Type} [∀ t, AddCommGroup (W t)]
  [∀ t, Module F (W t)]

/-- Ordinary pairing in the chosen affine section of the joint controls. -/
def First (Q : ∀ t, Source (Controls W) (W t)) : Prop :=
  ∀ t A y x, (Q t).test y ((Q t).rows.L A ((Q t).w x)) = (A t).val y x

omit [Fintype J] [DecidableEq J] [∀ t, LinearOrder (I t)] [∀ t, Fintype (I t)] in
theorem kills_column (Q : ∀ t, Source (Controls W) (W t)) (hf : First Q)
    (v : ∀ t, I t → W t) (A : allowed I W v) (t : J) (i : I t) (w : W t) :
    (Q t).test w ((Q t).rows.L A.val ((Q t).w (v t i))) = 0 := by
  rw [hf]
  have e := (A.val t).property (w + v t i)
  simpa only [map_add, LinearMap.add_apply, (A.val t).property w, A.property t i w,
    (A.val t).property (v t i), zero_add, add_zero] using e

/-- For sufficiently large ordinary spaces, there is one simultaneous
choice of tuples such that any compatible signed cochain family on
those tuples realizes the full plan. The only prescribed entries are
the starting strict upper triangle modulo two. -/
theorem joint_cochains (inverse : TensorInverse) (P : ∀ t, Plan (I t) (L+2)) :
    ∃ n : ℕ, ∀ (W : J → Type) [∀ t, AddCommGroup (W t)] [∀ t, Module F (W t)]
      [∀ t, Fintype (W t)], (∀ t, n ≤ finrank F (W t)) →
      ∀ Q : ∀ t, Source (Controls W) (W t), First Q →
      ∃ ω : Sample I W, ∀ (B : Type) [Fintype B] [DecidableEq B]
        (Y : Bits B → ∀ t, Fiber (I t) (L+2))
        (f : ↥(allowed I W (fun t => (ω t).val)) →ₗ[F] Bits B)
        (T : ∀ t, Switch (Q t).frame)
        (E : ∀ t i k, k < i → EntryData (Q t) (T t) L B ((ω t).val k) ((ω t).val i)
          (fun s => (Y s t).S.M k i)),
      (∀ t i k h A j, (E t i k h).σ j (f A) = (Q t).rows.χ j A.val) →
      (∀ t i k h, 0 < (P t).d i → ∃ ι : (Y 0 t).R →+ (E t i k h).Y,
        ι ((Y 0 t).S.A (Data.e i)) = (E t i k h).residual 0) →
      (∀ t i k, k < i → (Y 0 t).S.M k i ≡ (P t).entry k i [MOD 2]) →
      ∃ A, ∀ t, (P t).success (Y (f A) t) := by
  obtain ⟨n,hn⟩ := joint_controls inverse P
  refine ⟨n, ?_⟩
  intro W _ _ _ dim Q hf
  have hd (t : J) (A : Controls W) : (Q t).frame.b A A = (A t).val := by
    ext y x
    exact ((Q t).frame.b_diag A y x).trans (hf t A y x)
  obtain ⟨ω,hω⟩ := hn W dim (fun t => (Q t).frame.b) (fun t => (Q t).frame.b_symm) hd
  refine ⟨ω, ?_⟩
  intro B _ _ Y f T E aligned link h0
  let v : ∀ t, I t → W t := fun t => (ω t).val
  let U := allowed I W v
  let K := Fin (finrank F U)
  let e : ↥U ≃ₗ[F] Bits K := (Module.finBasis F U).equivFun
  let g : Bits K →ₗ[F] Bits B := f.comp e.symm.toLinearMap
  let E' := fun t i k h => (E t i k h).restrict g
  have agree (t : J) (i k : I t) (h : k < i) (A : U) (j : (Q t).rows.J) :
      (E' t i k h).σ j (e A) = (Q t).rows.χ j A.val := by
    change (E t i k h).σ j (f (e.symm (e A))) = _
    rw [e.symm_apply_apply]
    exact aligned t i k h A j
  have invariant (t : J) (i k : I t) (h : k < i) (s : Bits K) :
      ∃ z, (E' t i k h).residual s - (E' t i k h).residual 0 = (4 : ℕ) • z := by
    obtain ⟨A,rfl⟩ := e.surjective s
    exact (E' t i k h).unchanged _ A.val (agree t i k h A) (kills_column Q hf v A t i)
  have started (t : J) (i k : I t) (h : k < i) (hi : 0 < (P t).d i) :
      (E' t i k h).Lifts :=
    restrict_lifts (E t i k h) g _ (link t i k h hi) (first_lift (P t) (Y 0 t) (h0 t) i hi)
  let selected := fun t i k h hi =>
    (E' t i k h).selected (started t i k h hi) (invariant t i k h)
  obtain ⟨s,hs⟩ := hω K (fun a => Y (g a)) e.toLinearMap
    (fun p => (selected p.1 _ _ p.2.property.1 p.2.property.2).1)
    (fun p => (selected p.1 _ _ p.2.property.1 p.2.property.2).2.1)
    (by
      intro p A B'
      let t := p.1
      let k := p.2.val.1
      let i := p.2.val.2
      have h := p.2.property.1
      have row (a : U) (w : W t) :
          (Q t).test (v t k) ((Q t).rows.L a.val ((Q t).w w)) = 0 :=
        (hf t _ _ _).trans (a.property t k w)
      have hm := (selected t i k h p.2.property.2).2.2 (e A) (e B') A.val B'.val
        (agree t i k h A) (agree t i k h B') (row A) (row B')
        (kills_column Q hf v A t i) (kills_column Q hf v B' t i)
      simp only [fwdDiff, Int.cast_sub, Int.cast_natCast]
      rw [show (0 : Bits K) + e.toLinearMap A = e A from zero_add _,
        show (0 : Bits K) + e.toLinearMap B' = e B' from zero_add _]
      exact hm)
    (by
      intro a t i k h _
      have first := (E' t i k h).first a (invariant t i k h a)
      change (Y (g a) t).S.M k i ≡ (Y (g 0) t).S.M k i [MOD 2] at first
      rw [map_zero] at first
      exact first.trans (h0 t i k h))
  exact ⟨e.symm s,hs⟩

end Nilsson.Hessian

#print axioms Nilsson.Hessian.joint_cochains
