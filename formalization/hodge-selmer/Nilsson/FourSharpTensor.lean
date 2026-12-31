module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Weight support through all operations on finite tensor expressions

A tensor is given by its coordinates in the joint product, extended
to a splitting field. I indexes the basis of degree one and U the
finite set of slots. Different objects may be embedded as coordinate
blocks. The two pairing directions need only have weight zero.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp

open Finset

variable {K I X : Type*} [Field K] [Fintype I] [AddCommGroup X]

abbrev Tensor (K I U : Type*) := (U → I) → K

def weight (w : I → X) {U : Type*} [Fintype U] (x : U → I) : X := ∑ i, w (x i)

def Supported (w : I → X) (S : AddSubgroup X) {U : Type*} [Fintype U]
    (T : Tensor K I U) : Prop := ∀ x, T x ≠ 0 → weight w x ∈ S

def Neutral (w : I → X) (P : I → I → K) : Prop :=
  ∀ i j, P i j ≠ 0 → w i + w j = 0

def tensor {U V : Type} (A : Tensor K I U) (B : Tensor K I V) : Tensor K I (U ⊕ V) :=
  fun x => A (x ∘ Sum.inl) * B (x ∘ Sum.inr)

def contract {U : Type} (P : I → I → K) (A : Tensor K I (U ⊕ Bool)) : Tensor K I U :=
  fun x => ∑ i, ∑ j, P i j * A (Sum.elim x (fun b => if b then i else j))

def copair (P : I → I → K) : Tensor K I Bool := fun x => P (x true) (x false)

/-- The input family may include tensors on arbitrary auxiliary
summands of a finite joint product. -/
inductive Generated (input : ∀ (U : Type) [Fintype U], Tensor K I U → Prop)
    (P D : I → I → K) : ∀ {U : Type} [Fintype U], Tensor K I U → Prop
  | start {U : Type} [Fintype U] {A : Tensor K I U} (h : input U A) : Generated input P D A
  | scalar (c : K) : Generated input P D (fun _ : Empty → I => c)
  | inverse : Generated input P D (copair D)
  | pairing : Generated input P D (copair P)
  | zero {U : Type} [Fintype U] : Generated input P D (0 : Tensor K I U)
  | add {U : Type} [Fintype U] {A B : Tensor K I U}
      (a : Generated input P D A) (b : Generated input P D B) : Generated input P D (A+B)
  | scale {U : Type} [Fintype U] (c : K) {A : Tensor K I U}
      (a : Generated input P D A) : Generated input P D (c • A)
  | prod {U V : Type} [Fintype U] [Fintype V] {A : Tensor K I U} {B : Tensor K I V}
      (a : Generated input P D A) (b : Generated input P D B) : Generated input P D (tensor A B)
  | perm {U V : Type} [Fintype U] [Fintype V] (σ : U ≃ V) {A : Tensor K I U}
      (a : Generated input P D A) : Generated input P D (fun x => A (x ∘ σ))
  | trace {U : Type} [Fintype U] {A : Tensor K I (U ⊕ Bool)}
      (a : Generated input P D A) : Generated input P D (contract P A)

variable {w : I → X} {P D : I → I → K} {S : AddSubgroup X}
    {input : ∀ (U : Type) [Fintype U], Tensor K I U → Prop}

omit [Fintype I] in
theorem Neutral.copair_supported (h : Neutral w P) (S : AddSubgroup X) :
    Supported w S (copair P) := by
  intro x hx
  rw [weight,Fintype.sum_bool,h _ _ hx]
  exact S.zero_mem

theorem Supported.contract {U : Type} [Fintype U] {A : Tensor K I (U ⊕ Bool)}
    (h : Supported w S A) (hp : Neutral w P) : Supported w S (FourSharp.contract P A) := by
  intro x hx
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hi
  obtain ⟨hp',ha⟩ := mul_ne_zero_iff.mp hj
  have he := h _ ha
  simpa only [weight,Fintype.sum_sum_type,Fintype.sum_bool,Sum.elim_inl,Sum.elim_inr,
    ↓reduceIte,Bool.false_eq_true,hp i j hp',add_zero] using he

theorem Generated.support {U : Type} [Fintype U] {A : Tensor K I U}
    (h : Generated input P D A) (hp : Neutral w P) (hd : Neutral w D)
    (hs : ∀ (U : Type) [Fintype U] (B), input U B → Supported w S B) :
    Supported w S A := by
  induction h with
  | start h => exact hs _ _ h
  | scalar c => exact fun x _ => by simp [weight]
  | inverse => exact hd.copair_supported _
  | pairing => exact hp.copair_supported _
  | zero => exact fun _ h => False.elim (h rfl)
  | @add U _ A B _ _ ha hb =>
    intro x h
    by_cases hn : A x = (0:K)
    · apply hb
      simpa only [Pi.add_apply,hn,zero_add] using h
    exact ha _ hn
  | scale c _ ha =>
    intro x h
    exact ha _ (mul_ne_zero_iff.mp h).2
  | prod _ _ ha hb =>
    intro x h
    obtain ⟨hla,hlb⟩ := mul_ne_zero_iff.mp h
    rw [weight,Fintype.sum_sum_type]
    exact S.add_mem (ha _ hla) (hb _ hlb)
  | perm σ _ ha =>
    intro x h
    have e : weight w (x ∘ σ) = weight w x := Equiv.sum_comp σ (fun i => w (x i))
    rw [← e]
    exact ha _ h
  | trace _ ha => exact ha.contract hp

end Nilsson.FourSharp

#print axioms Nilsson.FourSharp.Supported.contract
#print axioms Nilsson.FourSharp.Generated.support
