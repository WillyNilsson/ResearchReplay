module

public import Nilsson.BitNormalize
public import Nilsson.BitSigns

/-! The orbit of a fixed regular polynomial and one selected square
bit. Each operator has exactly four normalized frames. -/

@[expose] public section
noncomputable section
namespace Nilsson.Bit
open Module
open scoped Classical

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

abbrev Frames (Q : Chart k E) := {P : Chart k E // ∀ x y, pulled P x y = pulled Q x y}

def isometry (Q : Chart k E) : Split.Iso k ≃ Frames Q where
  toFun U := ⟨Q.trans U.val,fun x y => U.property (Q x) (Q y)⟩
  invFun P := ⟨Q.symm.trans P.val,fun x y => by
    change pulled P.val (Q.symm x) (Q.symm y) = _
    rw [P.property]
    change Split.pair (Q (Q.symm x)) (Q (Q.symm y)) = _
    rw [Q.apply_symm_apply,Q.apply_symm_apply]⟩
  left_inv U := Subtype.ext (LinearEquiv.ext fun x => congrArg U.val (Q.apply_symm_apply x))
  right_inv P := Subtype.ext (LinearEquiv.ext fun x => congrArg P.val (Q.symm_apply_apply x))

def act (s : Labels k E) (P : Chart k E) : Operator k :=
  P.toLinearMap.comp ((Algebra.lmul k (k × E) (theta s)).comp P.symm.toLinearMap)

theorem act_realizes (s : Labels k E) (P : Chart k E) : realizes s P (act s P) := by
  intro x
  change P (theta s * P.symm (P x)) = _
  rw [P.symm_apply_apply]

theorem act_eq (s : Labels k E) (P : Chart k E) (T : Operator k) (ht : realizes s P T) :
    act s P = T := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := P.surjective x
  exact (act_realizes s P y).trans (ht y).symm

variable (s : Labels k E) (Q : Chart k E)

def orbit (hq : Normal s Q) (P : Frames Q) : {T // accepts s T} := by
  refine ⟨act s P.val,?_,P.val,act_realizes _ _,?_⟩
  · intro x y
    obtain ⟨u,rfl⟩ := P.val.surjective x
    obtain ⟨v,rfl⟩ := P.val.surjective y
    rw [act_realizes,act_realizes]
    change pulled P.val (theta s*u) v = pulled P.val u (theta s*v)
    rw [P.property,P.property,hq.assoc]
  rw [P.property,hq.test]
  exact IsSquare.mul_self _

def signed (hq : Normal s Q) (P : Frames Q) (w : Signs (k × E)) : Frames Q := by
  refine ⟨(signAction w).trans P.val,fun x y => ?_⟩
  change pulled P.val (w.val*x) (w.val*y) = _
  rw [P.property,hq.assoc,← mul_assoc,w.property,one_mul]

variable (hq : Normal s Q)

theorem signed_orbit (P : Frames Q) (w : Signs (k × E)) :
    orbit s Q hq (signed s Q hq P w) = orbit s Q hq P := by
  apply Subtype.ext
  apply act_eq
  intro x
  change act s P.val (P.val (w.val*x)) = P.val (w.val*(theta s*x))
  rw [act_realizes,mul_left_comm]

theorem signed_injective (P : Frames Q) : Function.Injective (signed s Q hq P) := by
  intro u v he
  have hh : P.val (u.val*1) = P.val (v.val*1) :=
    congrArg (fun D : Frames Q => D.val 1) he
  rw [mul_one,mul_one] at hh
  exact Subtype.ext (P.val.injective hh)

variable [Finite E] (d : finrank k E = 3)
include d

theorem signed_exhaust (P R : Frames Q) (he : orbit s Q hq P = orbit s Q hq R) :
    ∃ w, signed s Q hq P w = R := by
  let U := (R.val.trans P.val.symm).toLinearMap
  have heq : act s P.val = act s R.val := congrArg Subtype.val he
  have hh (x : k × E) : U (theta s*x) = theta s*U x := by
    apply P.val.injective
    change P.val (P.val.symm (R.val (theta s*x))) = _
    rw [P.val.apply_symm_apply,← act_realizes s R.val,← heq,← act_realizes s P.val]
    change _ = act s P.val (P.val (P.val.symm (R.val x)))
    rw [P.val.apply_symm_apply]
  let u := U 1
  have hu (x : k × E) : P.val (u*x) = R.val x := by
    rw [mul_comm,show x*u = U x from (commute d s U hh x).symm]
    exact P.val.apply_symm_apply (R.val x)
  have hs : u*u = 1 := by
    rw [← sub_eq_zero]
    apply pulled_left Q
    intro y
    rw [map_sub,LinearMap.sub_apply,sub_eq_zero,hq.assoc]
    have he' : pulled P.val (u*1) (u*y) = pulled R.val 1 y := by
      change Split.pair (P.val (u*1)) (P.val (u*y)) = _
      rw [hu,hu]
      rfl
    rwa [mul_one,P.property,R.property] at he'
  exact ⟨⟨u,hs⟩,Subtype.ext (LinearEquiv.ext hu)⟩

include hq in
theorem orbit_count (odd : (2 : k) ≠ 0) :
    Nat.card (Frames Q) = Nat.card {T // accepts s T} * 4 := by
  rw [← signs_count (E := E) odd]
  apply Split.fiber_card (orbit s Q hq)
  intro T
  obtain ⟨P,hP,hT⟩ := normalize d s Q hq _ T.property
  let R : Frames Q := ⟨P,hP⟩
  have ht : orbit s Q hq R = T := Subtype.ext (act_eq _ P _ hT)
  let f : Signs (k × E) → {W // orbit s Q hq W = T} :=
    fun w => ⟨signed s Q hq R w,(signed_orbit s Q hq R w).trans ht⟩
  have hi : Function.Injective f :=
    fun _ _ he => signed_injective s Q hq R (congrArg Subtype.val he)
  have hs : Function.Surjective f := by
    intro W
    obtain ⟨w,hw⟩ := signed_exhaust s Q hq d R W.val (ht.trans W.property.symm)
    exact ⟨w,Subtype.ext hw⟩
  exact ⟨(Equiv.ofBijective f ⟨hi,hs⟩).symm⟩

end Nilsson.Bit
end
