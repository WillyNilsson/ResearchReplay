module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-! The parity of the radical of every binary alternating pairing.
Splitting off a hyperbolic plane preserves the whole radical. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase
open LinearMap Module

abbrev F := ZMod 2
abbrev Pairing (V : Type*) [AddCommGroup V] [Module F V] := V →ₗ[F] Dual F V

variable {V : Type*} [AddCommGroup V] [Module F V]

def Alt (B : Pairing V) := ∀ x, B x x = 0

theorem swap (B : Pairing V) (alt : Alt B) (x y : V) : B x y = B y x := by
  have h := alt (x+y)
  simp only [map_add,LinearMap.add_apply,alt x,alt y,zero_add,add_zero] at h
  exact (show ∀ a b : F, b+a = 0 → a = b by decide) _ _ h

def segment (B : Pairing V) (x y : V) := (B x).prod (B y)

theorem onto_segment (B : Pairing V) (alt : Alt B) (x y : V) (h : B x y = 1) :
    Function.Surjective (segment B x y) := by
  rintro ⟨a,b⟩
  refine ⟨a • y + b • x,?_⟩
  have h' := (swap B alt y x).trans h
  simp [segment,map_add,map_smul,h,h',alt x,alt y]

def restrict (B : Pairing V) (N : Submodule F V) : Pairing N :=
  N.subtype.dualMap.comp (B.comp N.subtype)

theorem restrict_radical (B : Pairing V) (alt : Alt B) (x y : V) (h : B x y = 1) :
    let N := ker (segment B x y)
    Nonempty (ker (restrict B N) ≃ₗ[F] ker B) := by
  let N := ker (segment B x y)
  have h' := (swap B alt y x).trans h
  have memN (z : V) : z ∈ N ↔ B z x = 0 ∧ B z y = 0 := by
    simp [N,segment,swap B alt x z,swap B alt y z]
  have hr (z : N) : z ∈ ker (restrict B N) ↔ z.val ∈ ker B := by
    constructor
    · intro hz
      have hN := (memN z.val).mp z.property
      rw [mem_ker]
      apply LinearMap.ext
      intro v
      let u := v - (B x v) • y - (B y v) • x
      have hu : u ∈ N := by
        rw [memN]
        simp [u,map_sub,map_smul,alt x,alt y,h,h',swap B alt v x,swap B alt v y]
      have ht : B z.val u = 0 := DFunLike.congr_fun (mem_ker.mp hz) (⟨u,hu⟩ : N)
      rw [LinearMap.zero_apply]
      simpa only [u,map_sub,map_smul,hN.1,hN.2,smul_zero,sub_zero] using ht
    · intro hz
      rw [mem_ker]
      exact LinearMap.ext fun v => DFunLike.congr_fun (mem_ker.mp hz) v.val
  have hm (z : ker B) : z.val ∈ N := by
    rw [memN,mem_ker.mp z.property]
    exact ⟨rfl,rfl⟩
  exact ⟨{
    toFun := fun z => ⟨z.val.val,(hr z.val).mp z.property⟩
    invFun := fun z => ⟨⟨z.val,hm z⟩,(hr _).mpr z.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }⟩

theorem radical_parity [Finite V] (B : Pairing V) (alt : Alt B) :
    finrank F (ker B) % 2 = finrank F V % 2 := by
  generalize he : finrank F V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases hz : B = 0
    · rw [hz,ker_zero,finrank_top,he]
    have hn : ∃ x y, B x y ≠ 0 := by
      by_contra! h
      exact hz (LinearMap.ext fun x => LinearMap.ext fun y => h x y)
    obtain ⟨x,y,hxy⟩ := hn
    have hh := (show ∀ a : F, a ≠ 0 → a = 1 by decide) _ hxy
    let N := ker (segment B x y)
    have hd : 2 + finrank F N = n := by
      have h := (segment B x y).finrank_range_add_finrank_ker
      rw [range_eq_top.mpr (onto_segment B alt x y hh),finrank_top,finrank_prod,
        finrank_self,he] at h
      exact h
    obtain ⟨e⟩ := restrict_radical B alt x y hh
    have hp := ih (finrank F N) (by omega) (restrict B N) (fun v => alt v.val) rfl
    have her : finrank F (ker (restrict B N)) = finrank F (ker B) := e.finrank_eq
    omega

end Nilsson.ShaBase
end
