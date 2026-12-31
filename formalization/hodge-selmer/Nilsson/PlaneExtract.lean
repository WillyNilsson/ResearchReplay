module

public import Nilsson.PlaneSplit

/-!
A pair of maximal order splits off an orthogonal plane,
with the perfect pairing retained on the strictly smaller group.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Symplectic

open scoped Classical

variable {G H C : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup C]

section

variable {q : ℕ}

theorem split_plane [Finite H] (P : Perfect H C)
    (killed : ∀ v : H, (2^(q+1) : ℕ) • v = 0)
    (x y : H) (hy : (2^q : ℕ) • P.B x y ≠ 0) :
    ∃ R : Split H (ZMod (2^(q+1)) × ZMod (2^(q+1))),
      ∀ a (k : R.p.ker), P.B (R.s a) k.val = 0 := by
  let n := 2^(q+1)
  have hz : n • P.B x y = 0 := by rw [← map_nsmul,killed,map_zero]
  let j := cyclic (P.B x y) hz
  have hj : Function.Injective j := cyclic_injective _ _ (addOrderOf_eq_prime_pow hy hz)
  obtain ⟨f,hf⟩ := P.factor killed j hj (P.B.flip y)
  obtain ⟨g,hg⟩ := P.factor killed j hj (P.B x)
  have hf' (v : H) : j (f v) = P.B v y := DFunLike.congr_fun hf v
  have hg' (v : H) : j (g v) = P.B x v := DFunLike.congr_fun hg v
  have h1 : j 1 = P.B x y := cyclic_one _ _
  have fx : f x = 1 := hj ((hf' x).trans h1.symm)
  have fy : f y = 0 := hj (by rw [hf',P.alt,map_zero])
  have gx : g x = 0 := hj (by rw [hg',P.alt,map_zero])
  have gy : g y = 1 := hj ((hg' y).trans h1.symm)
  let p := f.prod g
  let s : ZMod n × ZMod n →+ H :=
    (cyclic x (killed x)).comp (AddMonoidHom.fst _ _) +
      (cyclic y (killed y)).comp (AddMonoidHom.snd _ _)
  have hs (a : ZMod n × ZMod n) : s a = a.1.val • x + a.2.val • y := by
    change cyclic x (killed x) a.1 + cyclic y (killed y) a.2 = _
    rw [cyclic_val,cyclic_val]
  have sec (a : ZMod n × ZMod n) : p (s a) = a := by
    rw [hs]
    apply Prod.ext
    · change f _ = _
      rw [map_add,map_nsmul,map_nsmul,fx,fy,smul_zero,add_zero,nsmul_eq_mul,mul_one,
        ZMod.natCast_zmod_val]
    change g _ = _
    rw [map_add,map_nsmul,map_nsmul,gx,gy,smul_zero,zero_add,nsmul_eq_mul,mul_one,
      ZMod.natCast_zmod_val]
  refine ⟨⟨p,s,sec⟩,fun a k => ?_⟩
  have hk : p k.val = 0 := AddMonoidHom.mem_ker.mp k.property
  have fk : f k.val = 0 := congrArg Prod.fst hk
  have gk : g k.val = 0 := congrArg Prod.snd hk
  have hxk : P.B x k.val = 0 := by rw [← hg',gk,map_zero]
  have hyk : P.B y k.val = 0 := by rw [P.skew,← hf',fk,map_zero,neg_zero]
  change P.B (s a) k.val = 0
  rw [hs,map_add,AddMonoidHom.add_apply,map_nsmul,map_nsmul,AddMonoidHom.nsmul_apply,
    AddMonoidHom.nsmul_apply,hxk,hyk,smul_zero,smul_zero,zero_add]

theorem extract [Finite H] (P : Perfect H C)
    (killed : ∀ v : H, (2^(q+1) : ℕ) • v = 0)
    (large : ¬ ∀ v : H, (2^q : ℕ) • v = 0) :
    ∃ (K : Type) (_ : AddCommGroup K) (_ : Finite K),
      Nat.card K < Nat.card H ∧ (∀ v : K, (2^(q+1) : ℕ) • v = 0) ∧
      Nonempty (Perfect K C) ∧
      Nonempty (H ≃+ (ZMod (2^(q+1)) × ZMod (2^(q+1))) × K) := by
  obtain ⟨x,hx⟩ := not_forall.mp large
  have he : ¬ ∀ y, (2^q : ℕ) • P.B x y = 0 := by
    intro hy
    apply hx
    apply P.iso.1
    rw [map_nsmul,map_zero]
    exact AddMonoidHom.ext hy
  obtain ⟨y,hy⟩ := not_forall.mp he
  obtain ⟨R,hr⟩ := split_plane P killed x y hy
  have hq : Fact (1 < 2^(q+1)) := ⟨one_lt_pow₀ (by decide : 1 < 2) (Nat.succ_ne_zero _)⟩
  refine ⟨R.p.ker,inferInstance,inferInstance,R.lt,fun v => ?_,⟨R.perfect P hr⟩,⟨R.equiv⟩⟩
  exact Subtype.ext (killed v.val)

end
end Nilsson.Symplectic
