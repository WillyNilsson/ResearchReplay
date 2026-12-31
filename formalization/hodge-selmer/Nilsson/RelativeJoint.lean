module

public import Nilsson.RelativeSelected
public import Nilsson.RelativeShift
public import Nilsson.QuadraticBranch

/-!
Eliminated arithmetic families need no comparison between their absolute
untested residuals and no source exponent bound. The selected columns
are tested on the translated controls while their mixed differences are
computed on relative columns at the origin.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian

open Obstruction Weighted Selmer Digits Module
open scoped Classical fwdDiff

attribute [local instance] Fiber.g Fiber.r Fiber.c Fiber.a
  Rows.finite Source.uGroup Source.zGroup Source.uModule Source.zModule
  Frame.uGroup Frame.zGroup Frame.uModule Frame.zModule
  EntryData.xGroup EntryData.yGroup

section Shift

variable {C W : Type} [AddCommGroup C] [Module F C] [AddCommGroup W] [Module F W]
  {Q : Source C W} {T : Switch Q.frame} {n : ℕ} {B : Type} {x y : W} {m : Bits B → ℕ}
    (P : EntryData Q T n B y x m)

include P in
theorem EntryData.shifted_comparison [Fintype B] [DecidableEq B] {K : Type}
    (c : Bits B) (g : Bits K →ₗ[F] Bits B) (a b : Bits K) :
    (↑(Δ_[a] (Δ_[b] (fun s => (↑(m (c + g s) / 2) : ℤ))) 0) : F) =
      (↑(m (g (a+b)) / 2) : F) - ↑(m (g a) / 2) -
        (↑(m (g b) / 2) - ↑(m (g 0) / 2)) := by
  simp only [fwdDiff,Int.cast_sub,Int.cast_natCast,zero_add,map_add,map_zero,add_zero]
  exact P.mixed_shift c _ _

end Shift

variable {J : Type} [Fintype J] [DecidableEq J] {I : J → Type} [∀ t, LinearOrder (I t)]
  [∀ t, Fintype (I t)] {L : ℕ}

theorem joint_relative (inverse : 0 < L → TensorInverse) (P : ∀ t, Plan (I t) (L+2)) :
    ∃ n : ℕ, ∀ (W : J → Type) [∀ t, AddCommGroup (W t)] [∀ t, Module F (W t)]
      [∀ t, Fintype (W t)], (∀ t, n ≤ finrank F (W t)) →
      ∀ Q : ∀ t, Source (Controls W) (W t), First Q →
      ∃ ω : Sample I W, ∀ (B : Type) [Fintype B] [DecidableEq B]
        (Y : Bits B → ∀ t, Fiber (I t) (L+2)) (f : Controls W →ₗ[F] Bits B)
        (T : ∀ t, Switch (Q t).frame)
        (E : ∀ t i k, k < i → EntryData (Q t) (T t) L B ((ω t).val k) ((ω t).val i)
          (fun s => (Y s t).S.M k i)),
      (∀ t i k h A j, (E t i k h).σ j (f A) = (Q t).rows.χ j A) →
      ∃ A, ∀ t, (P t).success (Y (f A) t) := by
  obtain ⟨n,hn⟩ := controls_at_depth inverse P
  refine ⟨n,?_⟩
  intro W _ _ _ dim Q hf
  have hd (t : J) (A : Controls W) : (Q t).frame.b A A = (A t).val := by
    ext y x
    exact ((Q t).frame.b_diag A y x).trans (hf t A y x)
  obtain ⟨ω,hω⟩ := hn W dim (fun t => (Q t).frame.b) (fun t => (Q t).frame.b_symm) hd
  refine ⟨ω,?_⟩
  intro B _ _ Y f T E aligned
  let v : ∀ t, I t → W t := fun t => (ω t).val
  let U := allowed I W v
  let K := Fin (finrank F U)
  let e : ↥U ≃ₗ[F] Bits K := (Module.finBasis F U).equivFun
  let g : Bits K →ₗ[F] Bits B := (f.comp U.subtype).comp e.symm.toLinearMap
  let D := fun t i k h => (E t i k h).restrict g
  choose A hA using fun t => extend_upper (ω t).val (ω t).property
    (fun k i => (↑((P t).entry k i) : F) - ↑((Y 0 t).S.M k i))
  have start (t : J) (i k : I t) (h : k < i) (s : Bits K) :
      (Y (f A + g s) t).S.M k i ≡ (P t).entry k i [MOD 2] := by
    let a := (e.symm s).val
    have eq : f A + g s = f (A+a) := (map_add f A a).symm
    rw [eq]
    have he := (E t i k h).variation (f (A+a)) (A+a) (aligned t i k h (A+a))
    rw [hf] at he
    change _ = _ + ((A t).val (v t k) (v t i) + (a t).val (v t k) (v t i)) at he
    have hz : (a t).val (v t k) (v t i) = 0 := (e.symm s).property t k (v t i)
    rw [hz,add_zero] at he
    exact (ZMod.natCast_eq_natCast_iff ..).mp (he.trans (by
      change _ + (A t).val ((ω t).val k) ((ω t).val i) = _
      rw [hA t i k h,add_sub_cancel]))
  have agree (t : J) (i k : I t) (h : k < i) (a : U) (j : (Q t).rows.J) :
      (D t i k h).σ j (e a) = (Q t).rows.χ j a.val := by
    change (E t i k h).σ j (f (e.symm (e a)).val) = _
    rw [e.symm_apply_apply]
    exact aligned t i k h a.val j
  have invariant (t : J) (i k : I t) (h : k < i) (s : Bits K) :
      ∃ z, (D t i k h).residual s - (D t i k h).residual 0 = (4 : ℕ) • z := by
    obtain ⟨a,rfl⟩ := e.surjective s
    exact (D t i k h).unchanged _ a.val (agree t i k h a) (kills_column Q hf v a t i)
  obtain ⟨s,hs⟩ := hω K (fun a => Y (f A + g a)) e.toLinearMap
    (fun p => ((E p.1 _ _ p.2.property.1).affine_good (f A) g))
    (by
      intro p s
      apply ((start p.1 _ _ p.2.property.1 s).dvd_iff (dvd_refl _)).mpr
      unfold Plan.entry
      split
      · exact dvd_pow_self 2 p.2.property.2.ne'
      exact dvd_zero _)
    (by
      intro p a b
      let t := p.1
      let k := p.2.val.1
      let i := p.2.val.2
      have h := p.2.property.1
      have row (u : U) (w : W t) :
          (Q t).test (v t k) ((Q t).rows.L u.val ((Q t).w w)) = 0 :=
        (hf t _ _ _).trans (u.property t k w)
      have hm := ((D t i k h).relative_selected (invariant t i k h)).2
        (e a) (e b) a.val b.val (agree t i k h a) (agree t i k h b)
        (row a) (row b) (kills_column Q hf v a t i) (kills_column Q hf v b t i)
      exact ((E t i k h).shifted_comparison (f A) g (e a) (e b)).trans hm)
    (fun s t i k h _ => start t i k h s)
  refine ⟨A + (e.symm s).val,?_⟩
  rw [map_add]
  exact hs

end Nilsson.Hessian
