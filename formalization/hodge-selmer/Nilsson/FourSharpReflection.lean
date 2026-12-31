module

public import Nilsson.FourSharpTensor
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Group.TypeTags.Basic

/-! # The short-tensor reflection obstruction for a one-choice orthogonal module -/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp.Reflection

open Finset

variable {K I : Type*} [Field K] {d : ℕ} (a : I → Option (Fin d))

def sign (K : Type*) [Field K] (i : Fin d) (x : I) : Additive Kˣ :=
  if a x = some i then Additive.ofMul (-1:Kˣ) else 0

def factor (K : Type*) [Field K] {U : Type} [Fintype U] (i : Fin d) (x : U → I) : K :=
  ((weight (sign a K i) x).toMul : Kˣ)

def tested (K : Type*) [Field K] (b : ℕ) (U : Type) [Fintype U] (A : Tensor K I U) : Prop :=
  Fintype.card U ≤ b ∧ ∀ i j x, factor a K i x * factor a K j x * A x = A x

theorem missing {U : Type} [Fintype U] (x : U → I) (h : Fintype.card U < d) :
    ∃ j : Fin d, ∀ i, a (x i) ≠ some j := by
  by_contra! h'
  choose f hf using h'
  have hi : Function.Injective f := by
    intro i j e
    have hh := hf i
    rwa [e,hf,Option.some.injEq,eq_comm] at hh
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_fin] at hc
  omega

theorem single {b : ℕ} (hb : b < d) {U : Type} [Fintype U] {A : Tensor K I U}
    (h : tested a K b U A) (i : Fin d) :
    Supported (sign a K i) ⊥ A := by
  intro x hx
  obtain ⟨j,hj⟩ := missing a x (h.1.trans_lt hb)
  have he : weight (sign a K j) x = 0 := sum_eq_zero fun k _ => ite_eq_right (hj k)
  have hf : factor a K j x = 1 := by rw [factor,he]; rfl
  have ht := h.2 i j x
  rw [hf,mul_one] at ht
  have hu : factor a K i x = 1 := mul_right_cancel₀ hx (ht.trans (one_mul _).symm)
  change weight (sign a K i) x = 0
  exact Additive.toMul.injective (Units.ext hu)

theorem bound [Fintype I] {U : Type} [Fintype U] {A : Tensor K I U}
    {P D : I → I → K} (i : Fin d)
    (hp : Neutral (sign a K i) P) (hd : Neutral (sign a K i) D) {b : ℕ}
    (h : Generated (tested a K b) P D A)
    (hm : ∃ x, factor a K i x * A x ≠ A x) : d ≤ b := by
  by_contra! hb
  have hs : Supported (sign a K i) ⊥ A :=
    h.support hp hd fun _ _ _ hh => single a hb hh i
  obtain ⟨x,hx⟩ := hm
  apply hx
  by_cases hn : A x = 0
  · rw [hn,mul_zero]
  have he : weight (sign a K i) x = 0 := hs _ hn
  have hf : factor a K i x = 1 := by rw [factor,he]; rfl
  rw [hf,one_mul]

end Nilsson.FourSharp.Reflection

#print axioms Nilsson.FourSharp.Reflection.single
#print axioms Nilsson.FourSharp.Reflection.bound
