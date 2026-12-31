module

public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The split four-dimensional space. Reflections give the two
transitivity statements used to count its ordered isotropic frames. -/

@[expose] public section
noncomputable section
namespace Nilsson.Split
open Module
open scoped Classical

abbrev V (k : Type*) := (k × k) × (k × k)

variable {k : Type*} [Field k]

def pair (x y : V k) := x.1.1 * y.2.1 + x.1.2 * y.2.2 + x.2.1 * y.1.1 + x.2.2 * y.1.2

theorem swap (x y : V k) : pair x y = pair y x := by unfold pair; ring

theorem plus (x y z : V k) : pair x (y+z) = pair x y + pair x z := by
  simp only [pair,Prod.fst_add,Prod.snd_add]
  ring

theorem scale (x y : V k) (t : k) : pair x (t • y) = t * pair x y := by
  simp only [pair,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

def form (k : Type*) [Field k] : LinearMap.BilinForm k (V k) where
  toFun x := {
    toFun := pair x
    map_add' := plus x
    map_smul' t y := scale x y t }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change pair (x+y) z = pair x z + pair y z
    rw [swap,plus,swap z x,swap z y]
  map_smul' t x := by
    apply LinearMap.ext
    intro z
    change pair (t • x) z = t * pair x z
    rw [swap,scale,swap]

def e : V k := ((1,0),(0,0))
def f : V k := ((0,1),(0,0))
def g : V k := ((0,0),(1,0))
def h : V k := ((0,0),(0,1))

theorem expand (x : V k) :
    x = x.1.1 • e + x.1.2 • f + x.2.1 • g + x.2.2 • h := by
  ext <;> simp [e,f,g,h]

theorem perfect (x : V k) (hx : ∀ y, pair x y = 0) : x = 0 := by
  have he := hx e
  have hf := hx f
  have hg := hx g
  have hh := hx h
  simp only [pair,e,f,g,h,mul_zero,mul_one,add_zero,zero_add] at he hf hg hh
  exact Prod.ext (Prod.ext hg hh) (Prod.ext he hf)

abbrev Iso (k : Type*) [Field k] :=
  {u : V k ≃ₗ[k] V k // ∀ x y, pair (u x) (u y) = pair x y}

def inv (U : Iso k) : Iso k :=
  ⟨U.val.symm,fun x y => by
    rw [← U.property (U.val.symm x) (U.val.symm y),
      LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]⟩

def comp (U W : Iso k) : Iso k :=
  ⟨W.val.trans U.val,fun x y => (U.property (W.val x) (W.val y)).trans (W.property _ _)⟩

theorem comp_apply (U W : Iso k) (x : V k) :
    (comp U W).val x = U.val (W.val x) := rfl

theorem inv_comp (U W : Iso k) : comp (inv U) (comp U W) = W := by
  apply Subtype.ext
  exact LinearEquiv.ext fun x => U.val.symm_apply_apply (W.val x)

theorem comp_inv (U W : Iso k) : comp U (comp (inv U) W) = W := by
  apply Subtype.ext
  exact LinearEquiv.ext fun x => U.val.apply_symm_apply (W.val x)

def make (u : V k →ₗ[k] V k) (hu : ∀ x y, pair (u x) (u y) = pair x y) : Iso k :=
  ⟨LinearEquiv.ofBijective u ((LinearMap.injective_iff_surjective).mp
    (show Function.Injective u from by
      apply LinearMap.ker_eq_bot.mp
      rw [eq_bot_iff]
      intro x hx
      apply (Submodule.mem_bot k).mpr
      apply perfect
      intro y
      rw [← hu,LinearMap.mem_ker.mp hx]
      simp [pair]) |> fun hs => ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩),hu⟩

theorem exchange (x y : V k)
    (hx : pair x x = 0) (hy : pair y y = 0) (ne : pair x y ≠ 0) :
    ∃ U : Iso k, U.val x = y ∧
      ∀ a, pair a x = 0 → pair a y = 0 → U.val a = a := by
  let d := x-y
  let b := pair x y
  let r : V k →ₗ[k] V k := LinearMap.id +
    ((b⁻¹ : k) • (form k d)).smulRight d
  have hr (a : V k) : r a = a + (pair a d / b) • d := by
    change a + (b⁻¹ * pair d a) • d = _
    rw [swap,div_eq_mul_inv,mul_comm]
  have hb : pair d d = -(2*b) := by
    change form k (x-y) (x-y) = _
    rw [map_sub (form k),LinearMap.sub_apply,map_sub,map_sub]
    change pair x x - pair x y - (pair y x - pair y y) = _
    rw [hx,hy,swap y x]
    unfold b
    ring
  have hi (a c : V k) : pair (r a) (r c) = pair a c := by
    rw [hr,hr,plus,swap _ c,plus,scale,swap c a,scale,
      swap (a+_) d,plus,scale,hb,swap d a]
    have hn : b ≠ 0 := ne
    field_simp
    ring
  refine ⟨make r hi,?_,fun a ha ha' => ?_⟩
  · have hh : pair x d = -b := by
      change form k x (x-y) = _
      rw [map_sub,show form k x x = 0 from hx,zero_sub]
      rfl
    change r x = y
    rw [hr,hh,neg_div,div_self (show b ≠ 0 from ne),neg_one_smul,← sub_eq_add_neg]
    exact sub_sub_cancel x y
  have hh : pair a d = 0 := by
    change form k a (x-y) = _
    rw [map_sub,show form k a x = 0 from ha,show form k a y = 0 from ha',sub_zero]
  change r a = a
  rw [hr,hh,zero_div,zero_smul,add_zero]

end Nilsson.Split
end
