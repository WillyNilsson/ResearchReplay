module

public import Nilsson.ShaKummerSite

/-! The selected place admits exactly one base-field embedding of the
quartic field, and its bit is the square test on that embedding. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase.Local.Site
open IntermediateField
open scoped Classical
attribute [local instance] Local.gg Local.ge Local.me Local.fe
variable {P C : Type*} [Fintype P] [AddCommGroup C] {ι : F →+ C}
  {E k L K Ω : Type*} [Field k] [Field L] [Field K] [Field Ω] [Algebra k L]
  [Algebra k K] [Algebra k Ω] [AddCommGroup E] [Module F E] [Fintype E] {M : Plane E}
  {J : Local P ι} {A : Action Gal(L/k) M} {x y : Gal(L/k) → E}
  {γ : Gal(L/k) → F} {p : P} {i : L →ₐ[k] Ω} {j : K →ₐ[k] Ω}
  (S : J.Site A x y γ p i.toRingHom j.toRingHom)

theorem lift_hom {B : Type*} [Field B] [Algebra k B] (f : B →ₐ[k] Ω)
    (h : ∀ z, f z ∈ Set.range j) : ∃ T : B →ₐ[k] K, j.comp T = f := by
  choose t ht using h
  let T : B →ₐ[k] K := {
    toFun := t
    map_zero' := (show Function.Injective j from j.injective) (by rw [ht,map_zero,map_zero])
    map_one' := (show Function.Injective j from j.injective) (by rw [ht,map_one,map_one])
    map_add' a b := (show Function.Injective j from j.injective) (by rw [ht,map_add,map_add,ht,ht])
    map_mul' a b := (show Function.Injective j from j.injective) (by rw [ht,map_mul,map_mul,ht,ht])
    commutes' c := (show Function.Injective j from j.injective) (by rw [ht,f.commutes,j.commutes]) }
  exact ⟨T,AlgHom.ext ht⟩

variable [FiniteDimensional k L] (hx : A.Cocycle x) (a : E)

include S

theorem factor_fixed (g : Gal(L/k)) :
    (∀ d, A.roots x (S.r d) (A.roots x g a) = A.roots x g a) ↔
      (∀ z : fixedField (A.stab x hx a), i (g (z : L)) ∈ Set.range j) := by
  simp only [← A.roots_mul x hx,A.same_iff x hx a,AlgEquiv.mul_apply]
  constructor
  · intro h z
    exact (S.field_fixed _).mpr (fun d => h d z)
  intro h d z
  exact (S.field_fixed _).mp (h z) d

variable [IsGalois k L] (trans : ∀ t, ∃ g, A.roots x g a = t)

include trans in
theorem factor_unique (T U : fixedField (A.stab x hx a) →ₐ[k] K) : T = U := by
  choose s hs using trans
  have he := (A.conjugates x hx a s hs i).2
  obtain ⟨b,hb⟩ := he (j.comp T)
  obtain ⟨c,hc⟩ := he (j.comp U)
  have heq : ∀ (t : E) (V : fixedField (A.stab x hx a) →ₐ[k] K),
      i.comp ((s t).toAlgHom.comp (fixedField (A.stab x hx a)).val) = j.comp V →
      J.A.roots J.x S.σ (S.π.symm t) = S.π.symm t := by
    intro t V hv
    apply S.π.injective
    rw [← S.roots,LinearEquiv.apply_symm_apply,← hs t]
    exact (S.factor_fixed hx a (s t)).mpr (fun z => ⟨V z,(DFunLike.congr_fun hv z).symm⟩) S.σ
  have hbc := S.π.symm.injective
    ((J.A.unique_root J.x S.σ S.three).unique (heq b T hb) (heq c U hc))
  subst c
  exact AlgHom.ext (fun z => (show Function.Injective j from j.injective) (DFunLike.congr_fun (hb.symm.trans hc) z))

include trans in
theorem factor_test {hn : (-1 : L) ≠ 1} {u : E → L}
    (hu : A.Lift x y γ (Kummer.galois k L hn) u) (ne : ∀ t, u t ≠ 0)
    (α : fixedField (A.stab x hx a)) (hα : (α : L) = u a ^ 2) :
    ∃ T : fixedField (A.stab x hx a) →ₐ[k] K,
      (∀ U, U = T) ∧ J.Tested p (squareBit (T α)) ∧
        ∀ v, J.difference v = ι (v p * squareBit (T α)) := by
  obtain ⟨b,hb,β,hβ,ht⟩ := S.root_test hu ne
  obtain ⟨g,hg⟩ := trans (S.π b)
  have hm := (S.factor_fixed hx a g).mp (fun d => by rw [hg,S.roots,hb])
  obtain ⟨T,hT⟩ := lift_hom (j := j)
    (i.comp (g.toAlgHom.comp (fixedField (A.stab x hx a)).val)) hm
  have he : T α = β := by
    apply (show Function.Injective j from j.injective)
    have hh : j (T α) = i (g (α : L)) := DFunLike.congr_fun hT α
    have hk : g (u a ^ 2) = u (A.roots x g a) ^ 2 := hu.square g a
    rw [hh,hα,hk,hg]
    exact hβ.symm
  rw [← he] at ht
  exact ⟨T,fun U => S.factor_unique hx a trans U T,ht,
    J.selected_bit p _ (J.tested_selected p _ ht)⟩

end Nilsson.ShaBase.Local.Site
end
