module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
The integral and rational tangent chain models. A cell coordinate is an
ordered pair consisting of a generator and a tangent direction.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine

variable {m : ℕ}

abbrev Axis (m : ℕ) := Fin m ⊕ Fin m
abbrev g (i : Fin m) : Axis m := Sum.inl i
abbrev k (i : Fin m) : Axis m := Sum.inr i
abbrev Pos (m : ℕ) := Axis m × Axis m
abbrev Tangent (R : Type*) (m : ℕ) := Axis m → R
abbrev Cells (R : Type*) (m : ℕ) := Pos m → R

/-- Coordinates remaining after cycles and two-faces. -/
def kept : Pos m → Prop
  | (.inl j,.inl t) => j ≠ t ∨ j.val+1 = m
  | (.inl j,.inr i) => i.val = 0 ∨ i.val = j.val+1
  | (.inr _,.inl _) => True
  | (.inr _,.inr i) => i.val = 0

instance (p : Pos m) : Decidable (kept p) := by
  rcases p with ⟨j|j,t|t⟩ <;> unfold kept <;> infer_instance

abbrev FreePos (m : ℕ) := {p : Pos m // kept p}
abbrev Normal (R : Type*) (m : ℕ) := FreePos m → R

@[simp] theorem kept_gg (j t : Fin m) : kept (g j,g t) ↔ j ≠ t ∨ j.val+1 = m := Iff.rfl
@[simp] theorem kept_gk (j i : Fin m) : kept (g j,k i) ↔ i.val = 0 ∨ i.val = j.val+1 := Iff.rfl
@[simp] theorem kept_kg (j t : Fin m) : kept (k j,g t) := trivial
@[simp] theorem kept_kk (j i : Fin m) : kept (k j,k i) ↔ i.val = 0 := Iff.rfl

theorem kept_vertical (l : Axis m) (i s : Fin m) (his : i.val + 1 = s.val) :
    kept (l,k s) ↔ l = g i := by
  cases l with
  | inl t =>
    change kept (g t,k s) ↔ g t = g i
    rw [kept_gk,Sum.inl.injEq]
    omega
  | inr t =>
    change kept (k t,k s) ↔ _ = _
    rw [kept_kk]
    exact iff_of_false (by omega) (by simp [g])

theorem dropped (p : Pos m) (hp : ¬kept p) :
    (∃ i : Fin m, i.val+1 < m ∧ p = (g i,g i)) ∨
    (∃ (l : Axis m) (i s : Fin m), i.val+1 = s.val ∧ l ≠ g i ∧ p = (l,k s)) := by
  rcases p with ⟨j|j,t|t⟩
  · change ¬kept (g j,g t) at hp
    rw [kept_gg] at hp
    have e : j = t := by omega
    subst t
    exact .inl ⟨j,by omega,rfl⟩
  · change ¬kept (g j,k t) at hp
    rw [kept_gk] at hp
    let i : Fin m := ⟨t.val-1,by omega⟩
    have hi : i.val+1 = t.val := by dsimp [i]; omega
    exact .inr ⟨g j,i,t,hi,by simp [g]; omega,rfl⟩
  · exact False.elim (hp trivial)
  · change ¬kept (k j,k t) at hp
    rw [kept_kk] at hp
    exact .inr ⟨k j,⟨t.val-1,by omega⟩,t,by simp; omega,by simp [k,g],rfl⟩

variable {R : Type*} [CommRing R]

/-- Difference of the tangent action and the identity. -/
def shear : Axis m → Tangent R m → Tangent R m
  | .inl i, x, .inr s => if i.val+1 = s.val then x (g i) else 0
  | _, _, _ => 0

@[simp] theorem shear_g (l : Axis m) (x : Tangent R m) (i : Fin m) :
    shear l x (g i) = 0 := by cases l <;> rfl
@[simp] theorem shear_k (x : Tangent R m) (i : Fin m) (t : Axis m) :
    shear (k i) x t = 0 := rfl
theorem shear_gk (x : Tangent R m) (i s : Fin m) :
    shear (g i) x (k s) = if i.val+1 = s.val then x (g i) else 0 := rfl

def tangentBoundary (A : Cells R m) (t : Axis m) : R :=
  ∑ l, shear l (fun x => A (l,x)) t

def cycles (R : Type*) [CommRing R] (m : ℕ) : Submodule R (Cells R m) where
  carrier := {A | ∀ i : Fin m, i.val + 1 < m → A (g i,g i) = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {_ _} x y i h => by rw [Pi.add_apply,x i h,y i h,zero_add]
  smul_mem' := fun _ _ x i h => by rw [Pi.smul_apply,x i h,smul_zero]

theorem cycle_iff (A : Cells R m) : A ∈ cycles R m ↔ tangentBoundary A = 0 := by
  constructor
  · intro h
    funext a
    apply Finset.sum_eq_zero
    rintro (j|j) _
    · cases a with
      | inl t => exact shear_g _ _ _
      | inr s =>
        rw [shear_gk]
        split
        · exact h j (by omega)
        rfl
    exact shear_k _ _ _
  intro e i hi
  let s : Fin m := ⟨i.val + 1,hi⟩
  have he := congrFun e (k s)
  rw [tangentBoundary, Finset.sum_eq_single (g i)] at he
  · simpa only [Pi.zero_apply,shear_gk,ite_eq_left (show i.val+1 = s.val from rfl)] using he
  · rintro (j|j) _ hji
    · change g j ≠ g i at hji
      have hj : j ≠ i := fun hj => hji (by rw [hj])
      exact (shear_gk _ _ s).trans (ite_eq_right (by dsimp [s]; omega))
    exact shear_k _ _ _
  · simp

def face (l t : Axis m) (x : Tangent R m) (p : Pos m) :=
  (if p.1 = t then shear l x p.2 else 0) - (if p.1 = l then shear t x p.2 else 0)

def twoFace (l t : Axis m) (x : Tangent R m) : cycles R m :=
  ⟨face l t x,fun _ _ => by simp [face]⟩

def faces (R : Type*) [CommRing R] (m : ℕ) : Submodule R (cycles R m) :=
  Submodule.span R {X | ∃ l t x, twoFace l t x = X}

theorem face_kept (l t : Axis m) (x : Tangent R m) (p : Pos m) (hp : kept p) :
    face l t x p = 0 := by
  by_cases he : l = t
  · subst l; simp [face]
  have van (a b : Axis m) (hne : a ≠ b) :
      (if p.1 = b then shear a x p.2 else 0) = 0 := by
    split
    · next h =>
      rcases p with ⟨c,y|s⟩
      · exact shear_g _ _ _
      change c = b at h
      subst c
      cases a with
      | inl i =>
        rw [shear_gk,ite_eq_right]
        intro hi
        exact hne ((kept_vertical b i s hi).mp hp).symm
      | inr i => exact shear_k _ _ _
    rfl
  rw [face,van _ _ he,van _ _ (Ne.symm he),sub_zero]

def normalize (R : Type*) [CommRing R] (m : ℕ) : cycles R m →ₗ[R] Normal R m where
  toFun := fun A p => A.val p.val
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def fill (X : Normal R m) (p : Pos m) : R := if h : kept p then X ⟨p,h⟩ else 0

def sectionCells (X : Normal R m) : cycles R m :=
  ⟨fill X,fun i hi => by rw [fill,dite_eq_right]; simp; omega⟩

@[simp] theorem normalize_section (X : Normal R m) : normalize R m (sectionCells X) = X := by
  funext p
  exact dite_eq_left p.property

theorem face_single (i s : Fin m) (his : i.val + 1 = s.val) (l : Axis m)
    (hl : l ≠ g i) (x : R) :
    face (g i) l (Pi.single (g i) x) = Pi.single (l,k s) x := by
  have vanish (t : Axis m) : shear l (Pi.single (g i) x) t = 0 := by
    rcases t with j|j
    · exact shear_g _ _ _
    cases l with
    | inl a => rw [shear_gk, Pi.single_eq_of_ne hl,ite_self]
    | inr a => exact shear_k _ _ _
  funext p
  rw [face,vanish,ite_self,sub_zero]
  rcases p with ⟨a,t|t⟩
  · rw [Pi.single_apply, shear_g,ite_self,ite_eq_right]
    simp [k]
  have e : i.val+1 = t.val ↔ t = s := by omega
  rw [shear_gk, Pi.single_eq_same,Pi.single_apply]
  simp [k,e,ite_and]

theorem faces_eq_ker (R : Type*) [CommRing R] (m : ℕ) :
    faces R m = LinearMap.ker (normalize R m) := by
  apply le_antisymm
  · rw [faces,Submodule.span_le]
    rintro _ ⟨l,t,x,rfl⟩
    exact LinearMap.mem_ker.mpr (funext fun p => face_kept l t x p.val p.property)
  intro A h
  have hh (p : Pos m) : ∃ X ∈ faces R m, X.val = Pi.single p (A.val p) := by
    by_cases hz : A.val p = 0
    · exact ⟨0,(faces _ _).zero_mem,by simp [hz]⟩
    have hp : ¬kept p := fun e => hz (congrFun (LinearMap.mem_ker.mp h) ⟨p,e⟩)
    rcases dropped p hp with ⟨i,hi,rfl⟩|⟨l,i,s,hi,hl,rfl⟩
    · exact (hz (A.property i hi)).elim
    exact ⟨twoFace (g i) l (Pi.single (g i) (A.val (l,k s))),
      Submodule.subset_span ⟨_,_,_,rfl⟩,face_single i s hi l hl _⟩
  choose X hX he using hh
  have eq : A = ∑ p, X p := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    funext p
    simp [he,Finset.sum_apply,Pi.single_apply]
  rw [eq]
  exact (faces R m).sum_mem fun p _ => hX p

abbrev TangentH1 (R : Type*) [CommRing R] (m : ℕ) := (cycles R m) ⧸ (faces R m)

/-- Explicit coordinates on the tangent homology of the cubical complex. -/
def normalEquiv (R : Type*) [CommRing R] (m : ℕ) :
    TangentH1 R m ≃ₗ[R] Normal R m :=
  (Submodule.quotEquivOfEq _ _ (faces_eq_ker R m)).trans
    ((normalize R m).quotKerEquivOfSurjective (fun X => ⟨sectionCells X,normalize_section X⟩))

theorem normalEquiv_mk (A : cycles R m) :
    normalEquiv R m (Submodule.Quotient.mk A) = normalize R m A := by
  rw [normalEquiv,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk]
  rfl

theorem tangent_free (R : Type*) [CommRing R] (m : ℕ) :
    Module.Free R (TangentH1 R m) :=
  Module.Free.of_equiv (normalEquiv R m).symm

def forbidden (m : ℕ) (u : Fin (m-1) × Axis m) : {p : Pos m // ¬ kept p} :=
  let i : Fin m := ⟨u.1.val,by omega⟩
  let s : Fin m := ⟨u.1.val+1,by omega⟩
  if e : u.2 = g i then
    ⟨(g i,g i),by simp [i]; omega⟩
  else
    ⟨(u.2,k s),fun h => e ((kept_vertical _ i s rfl).mp h)⟩

theorem forbidden_bij (m : ℕ) : Function.Bijective (forbidden m) := by
  constructor
  · rintro ⟨i,l⟩ ⟨j,t⟩ he
    have hh := congrArg Subtype.val he
    simp only [forbidden] at hh
    split_ifs at hh with e f f
    · simp [g] at hh
      rw [e,f]; simp [Fin.ext hh]
    · simp [g,k] at hh
    · simp [g,k] at hh
    · simp [k] at hh
      simp [hh,Fin.ext hh.2]
  rintro ⟨p,hp⟩
  rcases dropped p hp with ⟨i,hi,rfl⟩|⟨l,i,s,hi,hl,rfl⟩
  · refine ⟨(⟨i.val,by omega⟩,g i),?_⟩
    simp [forbidden]
  refine ⟨(⟨i.val,by omega⟩,l),?_⟩
  apply Subtype.ext
  simp [forbidden,hl,hi]

theorem free_pos_card (m : ℕ) : Fintype.card (FreePos m) = 2*m^2 + 2*m := by
  have he := Fintype.card_congr (Equiv.ofBijective _ (forbidden_bij m))
  rw [Fintype.card_subtype_compl] at he
  have hle := Fintype.card_subtype_le (kept (m := m))
  simp only [Pos,Axis,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin] at he hle
  change Fintype.card {p : Pos m // kept p} = _
  have hh : (m+m)*(m+m) = (m-1)*(m+m) + (2*m^2 + 2*m) := by
    cases m with
    | zero => rfl
    | succ n => rw [Nat.succ_sub_one]; ring
  have h := Nat.sub_add_cancel hle
  rw [← he,hh] at h
  exact Nat.add_left_cancel h

theorem tangent_rank (R : Type*) [CommRing R] [StrongRankCondition R] (m : ℕ) :
    Module.finrank R (TangentH1 R m) = 2*m^2 + 2*m := by
  rw [(normalEquiv R m).finrank_eq, Module.finrank_pi,free_pos_card]

end Nilsson.Affine
