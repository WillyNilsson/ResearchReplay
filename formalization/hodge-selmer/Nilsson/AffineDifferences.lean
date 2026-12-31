module

public import Nilsson.AffinePresentation
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Abel

/-!
Arbitrary-order finite differences in the integral presentation.
The expansion and its alternating laws are valid for abelian targets
with torsion.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine.Edge

variable {I S B : Type*} [DecidableEq I] [AddCommGroup S] [AddCommGroup B]

def iter : List (I × S) → ((I → S) → B) → (I → S) → B
  | [], f => f
  | (j,a)::l, f => diff j a (iter l f)

theorem iter_push (l : List (I × S)) (j : I) (a : S) (f : (I → S) → B) :
    iter ((j,a)::l) f = iter l (diff j a f) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨k,b⟩
    change diff j a (diff k b (iter l f)) = diff k b (iter l (diff j a f))
    rw [diff_comm j k,← ih]
    rfl

theorem iter_perm {l t : List (I × S)} (h : l.Perm t) (f : (I → S) → B) :
    iter l f = iter t f := by
  induction h with
  | nil => rfl
  | cons p h ih => rcases p with ⟨i,a⟩; rw [iter,iter,ih]
  | swap p q l =>
    rcases p with ⟨i,a⟩
    rcases q with ⟨j,b⟩
    simp only [iter]
    rw [diff_comm]
  | trans _ _ ih ih' => exact ih.trans ih'

theorem iter_zero (l : List (I × S)) : iter l (0 : (I → S) → B) = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih => rcases p with ⟨i,a⟩; rw [iter,ih,diff_zero]

theorem iter_neg (l : List (I × S)) (f : (I → S) → B) : iter l (-f) = -iter l f := by
  induction l with
  | nil => rfl
  | cons p l ih => rcases p with ⟨i,a⟩; rw [iter,iter,ih,diff_neg]

theorem iter_add (l : List (I × S)) (f g : (I → S) → B) :
    iter l (f+g) = iter l f + iter l g := by
  induction l with
  | nil => rfl
  | cons p l ih => rcases p with ⟨i,a⟩; rw [iter,iter,iter,ih,diff_add]

theorem iter_zsmul (l : List (I × S)) (z : ℤ) (f : (I → S) → B) :
    iter l (z • f) = z • iter l f := by
  induction l with
  | nil => rfl
  | cons p l ih => rcases p with ⟨i,a⟩; rw [iter,iter,ih,diff_zsmul]

def step (p : I × S) := unit p.1 p.2

theorem expansion (l : List (I × S)) (f : (I → S) → B) (p : I → S) :
    f (p + (l.map step).sum) = (l.sublists'.map fun u => iter u f p).sum := by
  induction l generalizing f with
  | nil => simp [iter]
  | cons x l ih =>
    rcases x with ⟨j,a⟩
    simp only [List.map_cons,List.sum_cons,List.sublists'_cons,List.map_append,List.map_map,
      Function.comp_def,iter_push,List.sum_append]
    rw [← ih,← ih (diff j a f),diff,step]
    simp only
    rw [add_comm (unit _ _),← add_assoc]
    abel

variable {f : Family I S B} (h : Relations f)

include h

theorem Relations.iter_skew (l : List (I × S)) (i j : I) (a : S) :
    iter ((j,a)::l) (f i) = -iter ((i,a)::l) (f j) := by
  rw [iter_push,iter_push,h.skew,iter_neg]

theorem Relations.iter_increment (l : List (I × S)) (i j : I) (a b : S) :
    iter ((j,a+b)::l) (f i) = iter ((j,a)::l) (f i) + iter ((j,b)::l) (f i) := by
  rw [iter_push,iter_push,iter_push,h.increment,iter_add]

theorem Relations.iter_scale (l : List (I × S)) (i j : I) (z : ℤ) (a : S) :
    iter ((j,z • a)::l) (f i) = z • iter ((j,a)::l) (f i) := by
  rw [iter_push,iter_push,h.scale,iter_zsmul]

theorem Relations.iter_swap (l : List (I × S)) (i j k : I) (a b : S) :
    iter ((j,a)::(k,b)::l) (f i) = -iter ((j,b)::(k,a)::l) (f i) := by
  rw [iter_push,iter_push,iter_push,iter_push,h.swap_parameters,iter_neg]

theorem Relations.no_row (l : List (I × S)) (i : I) (hi : i ∈ l.map Prod.fst) :
    iter l (f i) = 0 := by
  classical
  obtain ⟨⟨j,a⟩,he,hj⟩ := List.mem_map.mp hi
  change j = i at hj
  subst j
  rw [iter_perm (List.perm_cons_erase he),iter_push,h.self,iter_zero]

variable [Module ℚ S]

theorem Relations.distinct (l : List (I × S)) (i : I) (hn : iter l (f i) ≠ 0) :
    (i::l.map Prod.fst).Nodup ∧ (l.map Prod.snd).Nodup := by
  classical
  induction l with
  | nil => simp
  | cons p l ih =>
    rcases p with ⟨j,a⟩
    have e : iter l (f i) ≠ 0 := fun h0 => hn (by rw [iter,h0,diff_zero])
    obtain ⟨hi,ha⟩ := ih e
    have he := (List.nodup_cons.mp hi).2
    have h1 : i ∉ ((j,a)::l).map Prod.fst := fun h' => hn (h.no_row _ _ h')
    have h2 : j ∉ l.map Prod.fst := by
      intro hj
      apply hn
      rw [h.iter_skew,h.no_row,neg_zero]
      exact List.mem_map.mpr (by
        obtain ⟨z,hz,hz'⟩ := List.mem_map.mp hj
        exact ⟨z,List.mem_cons_of_mem _ hz,hz'⟩)
    have h3 : a ∉ l.map Prod.snd := by
      intro hh
      obtain ⟨⟨k,b⟩,hk,hb⟩ := List.mem_map.mp hh
      change b = a at hb
      subst b
      apply hn
      rw [iter_perm ((List.perm_cons_erase hk).cons (j,a)),iter_push,iter_push,
        h.repeat_parameter,iter_zero]
    exact ⟨List.nodup_cons.mpr ⟨h1,List.nodup_cons.mpr ⟨h2,he⟩⟩,
      List.nodup_cons.mpr ⟨h3,ha⟩⟩

end Nilsson.Affine.Edge
