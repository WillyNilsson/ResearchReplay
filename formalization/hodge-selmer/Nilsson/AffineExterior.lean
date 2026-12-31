module

public import Nilsson.AffinePatterns
public import Nilsson.AffineMotion

/-!
The integral presentation map to the actual exterior power of the
affine extension with an arbitrary finite tangent basis and s parameters.
Each finite difference in a distinct parameter slot replaces one column.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine.Edge
open Module exteriorPower

abbrev Param (s : ℕ) := Fin s → ℚ
abbrev Point (I : Type*) (s : ℕ) := I → Param s
abbrev Ambient (I : Type*) (s : ℕ) := Letters I s → ℚ
abbrev Exterior (I : Type*) (s : ℕ) := ⋀[ℚ]^(s+1) (Ambient I s)

variable {I : Type*} [DecidableEq I] {s : ℕ}

def std (a : Letters I s) : Ambient I s := Pi.single a 1
def param (t : Fin s) : Param s := Pi.single t 1

theorem param_span (s : ℕ) : Submodule.span ℚ (Set.range (param (s := s))) = ⊤ := by
  have he : (param (s := s)) = (Pi.basisFun ℚ (Fin s) : Fin s → Param s) := by
    funext j
    simp [param,Pi.basisFun_apply]
  rw [he,Basis.span_eq]

def col (P : Point I s) (t : Fin s) : Ambient I s
  | .inl j => P j t
  | .inr u => if u = t then 1 else 0

def blade (x : Ambient I s) (v : Fin s → Ambient I s) : Exterior I s :=
  ιMulti ℚ (s+1) (Fin.cons x v)

omit [DecidableEq I] in
theorem blade_head (x y : Ambient I s) (v : Fin s → Ambient I s) :
    blade (x+y) v = blade x v + blade y v := by
  have he (z : Ambient I s) : (Fin.cons z v : Fin (s+1) → Ambient I s) =
      Function.update (Fin.cons x v) 0 z := by
    funext i
    refine Fin.cases (by simp) (fun j => ?_) i
    simp
  rw [blade,blade,blade,he (x+y),(ιMulti ℚ _ (M := Ambient I s)).map_update_add,← he,← he]

omit [DecidableEq I] in
theorem blade_move (x : Ambient I s) (v w : Fin s → Ambient I s)
    (h : ∀ t, ∃ c : ℚ, w t = v t + c • x) : blade x w = blade x v := by
  rw [blade,blade]
  refine shift_slots _ 0 _ _ ?_ ?_
  · rfl
  intro i
  exact Fin.cases ⟨0,by simp⟩ h i

def graph (I : Type*) [DecidableEq I] (s : ℕ) : Family I (Param s) (Exterior I s) :=
  fun i P => blade (std (.inl i)) (col P)

theorem col_add (i : I) (P : Point I s) (a : Param s) (t : Fin s) :
    col (P + unit i a) t = col P t + a t • std (.inl i) := by
  funext l
  rcases l with j|u
  · by_cases h : j = i <;> simp [col,unit,std,h]
  simp [col,std]

theorem graph_relations (I : Type*) [DecidableEq I] (s : ℕ) : Relations (graph I s) := by
  constructor
  · intro i P a
    exact blade_move _ _ _ (fun t => ⟨a t,col_add _ _ _ _⟩)
  intro i j _ P a
  unfold graph
  rw [← blade_head,← blade_head]
  apply blade_move
  intro t
  refine ⟨a t,?_⟩
  rw [← add_assoc,col_add,col_add,smul_add,add_assoc]

def inserted (l : Matching I (Fin s)) (P : Point I s) (u : Fin s) : Ambient I s :=
  match slots l u with
  | .inl i => std (.inl i)
  | .inr t => col P t

def partialBlade (i : I) (l : Matching I (Fin s)) (P : Point I s) :=
  blade (std (.inl i)) (inserted l P)

theorem inserted_fresh (l : Matching I (Fin s)) (P : Point I s) (t : Fin s)
    (ht : t ∉ l.map Prod.snd) : inserted l P t = col P t := by
  rw [inserted,(slots_inr l t t).mpr ⟨rfl,ht⟩]

theorem inserted_update (l : Matching I (Fin s)) (P : Point I s) (j : I) (t : Fin s) :
    inserted ((j,t)::l) P = Function.update (inserted l P) t (std (.inl j)) := by
  funext u
  by_cases hu : u = t
  · subst u; simp [inserted,slots]
  simp [inserted,slots,hu]

theorem inserted_offset (l : Matching I (Fin s)) (P : Point I s) (j : I) (t : Fin s)
    (q : ℚ) (ht : t ∉ l.map Prod.snd) :
    inserted l (P + unit j (q • param t)) =
      Function.update (inserted l P) t (inserted l P t + q • std (.inl j)) := by
  funext u
  by_cases hu : u = t
  · subst u
    rw [Function.update_self,inserted_fresh _ _ _ ht,inserted_fresh _ _ _ ht,col_add]
    simp [param]
  rw [Function.update_of_ne hu,inserted,inserted]
  cases he : slots l u with
  | inl a => rfl
  | inr v =>
    have hv := ((slots_inr l u v).mp he).1
    subst v
    simp [col_add,param,hu]

omit [DecidableEq I] in
theorem blade_update (x : Ambient I s) (v : Fin s → Ambient I s) (t : Fin s) (q : ℚ)
    (z : Ambient I s) :
    blade x (Function.update v t (v t + q • z)) =
      blade x v + q • blade x (Function.update v t z) := by
  have he (y : Ambient I s) : (Fin.cons x (Function.update v t y) : Fin (s+1) → Ambient I s) =
      Function.update (Fin.cons x v) t.succ y := by
    funext i
    refine Fin.cases (by simp [Ne.symm (Fin.succ_ne_zero t)]) (fun j => ?_) i
    by_cases h : j = t <;> simp [h]
  rw [blade,blade,blade,he,he,(ιMulti ℚ _ (M := Ambient I s)).map_update_add,
    (ιMulti ℚ _ (M := Ambient I s)).map_update_smul,← he,Function.update_eq_self]

theorem partial_diff (i j : I) (t : Fin s) (q : ℚ) (l : Matching I (Fin s))
    (ht : t ∉ l.map Prod.snd) :
    diff j (q • param t) (partialBlade i l) = q • partialBlade i ((j,t)::l) := by
  funext P
  simp only [diff,partialBlade,Pi.smul_apply,inserted_offset l P j t q ht,inserted_update,
    blade_update,add_sub_cancel_left]

theorem iter_raw (i : I) (l : Matching I (Fin s)) (hc : (l.map Prod.snd).Nodup) :
    iter (raw param l) (graph I s i) = partialBlade i l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨j,t⟩
    obtain ⟨ht,hc'⟩ := List.nodup_cons.mp hc
    change diff j (param t) (iter (raw param l) (graph I s i)) = _
    rw [ih hc']
    simpa using partial_diff i j t 1 l ht

def basisTerm (w : Layout I s) : Exterior I s := ιMulti ℚ (s+1) (std ∘ w)

theorem partial_zero (i : I) (l : Matching I (Fin s)) :
    partialBlade i l 0 = basisTerm (layout i l) := by
  rw [partialBlade,blade,basisTerm]
  congr 1
  funext k
  refine Fin.cases rfl (fun t => ?_) k
  change inserted l 0 t = std (slots l t)
  rw [inserted]
  cases slots l t
  · rfl
  funext a
  cases a <;> simp [col,std,Pi.single_apply]

theorem atom_graph (b : Block I (Fin s)) (h : b.pairs ≠ []) (q : ℚ) :
    atom param (graph I s) b.head b.pairs q 0 = q • basisTerm b.layout := by
  obtain ⟨i,l,hr,hc⟩ := b
  cases l with
  | nil => contradiction
  | cons p l =>
    rcases p with ⟨j,t⟩
    obtain ⟨ht,hc'⟩ := List.nodup_cons.mp hc
    change diff j (q • param t) (iter (raw param l) (graph I s i)) 0 = _
    rw [iter_raw i l hc',partial_diff i j t q l ht,Pi.smul_apply,partial_zero]
    rfl

end Nilsson.Affine.Edge
