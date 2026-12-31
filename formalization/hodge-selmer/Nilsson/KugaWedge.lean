module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A decomposable nonzero exterior vector determines its underlying
subspace. No assumptions on its dimension in the ambient space. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open Module LinearMap ExteriorAlgebra

variable {K T : Type*} [Field K] [AddCommGroup T] [Module K T] {n : ℕ}

theorem wedge_ne_zero {v : Fin n → T} (hv : LinearIndependent K v) :
    ιMulti K n v ≠ 0 := by
  let S := Submodule.span K (Set.range v)
  let b : Basis (Fin n) K S := Basis.span hv
  obtain ⟨p,hp⟩ := LinearMap.exists_extend (LinearMap.id : S →ₗ[K] S)
  let f := b.det.compLinearMap p
  have he : f v = 1 := by
    have e : (fun i => p (v i)) = b := by
      funext i
      rw [← Basis.coe_span_apply hv i]
      exact LinearMap.congr_fun hp (b i)
    unfold f
    rw [AlternatingMap.compLinearMap_apply,e,b.det_self]
  intro hz
  have hs : exteriorPower.ιMulti K n v = 0 := Subtype.ext hz
  rw [← exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,hs,map_zero] at he
  exact zero_ne_one he

theorem wedge_annihilator {v : Fin n → T} (hv : LinearIndependent K v) (t : T) :
    ι K t * ιMulti K n v = 0 ↔ t ∈ Submodule.span K (Set.range v) := by
  constructor
  · intro h
    by_contra ht
    apply wedge_ne_zero (hv.finCons ht)
    have ht' : Matrix.vecTail (Fin.cons t v) = v := by
      funext i
      simp only [Matrix.vecTail,Function.comp_apply,Fin.cons_succ]
    rw [ιMulti_succ_apply,ht',Fin.cons_zero,h]
  · intro ht
    induction ht using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      exact ι_mul_prod_list v i
    | zero => rw [map_zero,zero_mul]
    | add x y _ _ hx hy => rw [map_add,add_mul,hx,hy,zero_add]
    | smul a x _ hx => rw [map_smul,smul_mul_assoc,hx,smul_zero]

theorem wedge_transport {V : Type*} [AddCommGroup V] [Module K V]
    (f : T →ₗ[K] V) (v : Fin n → T) :
    ExteriorAlgebra.map f (ιMulti K n v) = ιMulti K n (f ∘ v) := by
  induction n with
  | zero => rw [ιMulti_zero_apply,map_one,ιMulti_zero_apply]
  | succ n ih =>
    rw [ιMulti_succ_apply,ιMulti_succ_apply,map_mul,ExteriorAlgebra.map_apply_ι,ih]
    rfl

theorem top_alternating {V : Type*} [AddCommGroup V] [Module K V]
    (f : T [⋀^Fin n]→ₗ[K] V) (b : Basis (Fin n) K T) (g : End K T) :
    f (g ∘ b) = LinearMap.det g • f b := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro d
  rw [map_sub,map_smul,sub_eq_zero]
  let F := d.compAlternatingMap f
  change F (g ∘ b) = LinearMap.det g • F b
  conv_lhs => rw [F.eq_smul_basis_det b]
  rw [_root_.smul_apply,b.det_comp,b.det_self,mul_one,smul_eq_mul,smul_eq_mul,mul_comm]

end Nilsson.Kuga
