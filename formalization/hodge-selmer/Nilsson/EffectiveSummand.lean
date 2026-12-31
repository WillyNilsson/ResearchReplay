module

public import Nilsson.EffectiveHom
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-! # Splitting the evaluation map over the rational field -/

@[expose] public section
noncomputable section
namespace Nilsson.Effective

open scoped TensorProduct

variable {K P U S A B : Type*} [Field K]
    [AddCommGroup P] [Module K P] [AddCommGroup U] [Module K U]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    {ρ : S → P →ₗ[K] P} {σ : S → U →ₗ[K] U}
    {α : S → A →ₗ[K] A} {β : S → B →ₗ[K] B}

def Semisimple (ρ : S → P →ₗ[K] P) : Prop :=
  ∀ W, Stable ρ W → ∃ D, Stable ρ D ∧ IsCompl W D

structure Summand (ρ : S → P →ₗ[K] P) (σ : S → U →ₗ[K] U) where
  incl : P →ₗ[K] U
  proj : U →ₗ[K] P
  incl_map : Equivariant ρ σ incl
  proj_map : Equivariant σ ρ proj
  splits : ∀ x, proj (incl x) = x

theorem Equivariant.apply {f : P →ₗ[K] U} (h : Equivariant ρ σ f) (s : S) (v : P) :
    f (ρ s v) = σ s (f v) := LinearMap.congr_fun (h s) v

/-- An equivariant section is obtained by inverting on a stable
complement to the kernel. -/
def split {f : P →ₗ[K] U} (hf : Equivariant ρ σ f) (surj : Function.Surjective f)
    (sem : Semisimple ρ) : Summand σ ρ := by
  let D := (sem _ hf.ker).choose
  have hd : Stable ρ D := (sem _ hf.ker).choose_spec.1
  have hc : IsCompl (LinearMap.ker f) D := (sem _ hf.ker).choose_spec.2
  have hi {x y : P} (hx : x ∈ D) (hy : y ∈ D) (he : f x = f y) : x = y := by
    apply sub_eq_zero.mp
    exact Submodule.disjoint_def.mp hc.disjoint _ (LinearMap.mem_ker.mpr
      (by rw [map_sub,he,sub_self])) (D.sub_mem hx hy)
  have bij : Function.Bijective (f.domRestrict D) := by
    constructor
    · exact fun x y h => Subtype.ext (hi x.property y.property h)
    intro u
    obtain ⟨x,rfl⟩ := surj u
    have hx : x ∈ LinearMap.ker f ⊔ D := by rw [hc.sup_eq_top]; trivial
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    refine ⟨⟨z,hz⟩,?_⟩
    change f z = f (y+z)
    rw [map_add,LinearMap.mem_ker.mp hy,zero_add]
  let e := LinearEquiv.ofBijective _ bij
  let g := D.subtype.comp e.symm.toLinearMap
  have hg (x) : f (g x) = x := e.apply_symm_apply x
  refine ⟨g,f,?_,hf,hg⟩
  intro s
  apply LinearMap.ext
  intro x
  change g (σ s x) = ρ s (g x)
  apply hi (e.symm _).property (hd s _ (e.symm x).property)
  change f (g (σ s x)) = f (ρ s (g x))
  rw [hg,hf.apply,hg]

namespace Summand

def trans (f : Summand ρ σ) (g : Summand σ α) : Summand ρ α where
  incl := g.incl.comp f.incl
  proj := f.proj.comp g.proj
  incl_map := by
    intro s
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, f.incl_map.apply, g.incl_map.apply]
  proj_map := by
    intro s
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, g.proj_map.apply, f.proj_map.apply]
  splits := by intro x; simp [g.splits,f.splits]

def product (ρ : S → P →ₗ[K] P) (α : S → A →ₗ[K] A) :
    S → (P ⊗[K] A) →ₗ[K] (P ⊗[K] A) := fun s => TensorProduct.map (ρ s) (α s)

def tensor (f : Summand ρ σ) (g : Summand α β) : Summand (product ρ α) (product σ β) where
  incl := TensorProduct.map f.incl g.incl
  proj := TensorProduct.map f.proj g.proj
  incl_map := by
    intro s
    apply TensorProduct.ext'
    intro x y
    simp only [product,LinearMap.comp_apply,TensorProduct.map_tmul,
      f.incl_map.apply,g.incl_map.apply]
  proj_map := by
    intro s
    apply TensorProduct.ext'
    intro x y
    simp only [product,LinearMap.comp_apply,TensorProduct.map_tmul,
      f.proj_map.apply,g.proj_map.apply]
  splits := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul x y => simp [f.splits,g.splits]
    | add x y hx hy => rw [map_add,map_add,hx,hy]

end Summand

open Summand

def evaluation (C : Submodule K (P →ₗ[K] U)) : (P ⊗[K] C) →ₗ[K] U :=
  TensorProduct.lift C.subtype.flip

theorem eval_tmul (C : Submodule K (P →ₗ[K] U)) (x : P) (f : C) :
    evaluation C (x ⊗ₜ[K] f) = f.val x := rfl

/-- In Proposition ef take P = V^⊗d, C = Hom_S(P,U) with the
conjugation action. The sources A and B have degrees d and w−d. -/
def realize (C : Submodule K (P →ₗ[K] U)) (τ : S → C →ₗ[K] C)
    (nonzero : C ≠ ⊥) (conjugation : ∀ s f x, (τ s f).val (ρ s x) = σ s (f.val x))
    (simple : Simple σ ⊤) (sem : Semisimple (product ρ τ))
    (left : Summand ρ α) (right : Summand τ β) : Summand σ (product α β) := by
  have he : Equivariant (product ρ τ) σ (evaluation C) := by
    intro s
    apply TensorProduct.ext'
    intro x f
    simp only [product,LinearMap.comp_apply,TensorProduct.map_tmul,eval_tmul,conjugation]
  have hn : evaluation C ≠ 0 := by
    intro h
    apply nonzero
    apply eq_bot_iff.mpr
    intro f hf
    change f = 0
    apply LinearMap.ext
    intro x
    exact (eval_tmul C x ⟨f,hf⟩).symm.trans (by rw [h]; rfl)
  exact (split he (he.surjective hn simple) sem).trans (left.tensor right)

end Nilsson.Effective

#print axioms Nilsson.Effective.split
#print axioms Nilsson.Effective.Summand.tensor
#print axioms Nilsson.Effective.realize
