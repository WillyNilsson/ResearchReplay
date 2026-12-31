module

public import Nilsson.AffineGenerators

/-!
Sign ambiguity in the integral presentation. Once the set of occupied
rows and the set of parameter slots are fixed, every matching gives
the same generator up to sign, for every rational scale and position.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine.Edge

variable {I J S B : Type*} [DecidableEq I] [AddCommGroup S] [Module ℚ S] [AddCommGroup B]

abbrev Matching (I J : Type*) := List (I × J)

def raw (τ : J → S) (l : Matching I J) : List (I × S) := l.map fun p => (p.1,τ p.2)

def weighted (τ : J → S) (q : ℚ) : Matching I J → List (I × S)
  | [] => []
  | (j,t)::l => (j,q • τ t)::raw τ l

omit [DecidableEq I] in
theorem weighted_one (τ : J → S) (l : Matching I J) : weighted τ 1 l = raw τ l := by
  cases l with
  | nil => rfl
  | cons p l => rcases p with ⟨j,t⟩; simp [weighted,raw]

def atom (τ : J → S) (F : Family I S B) (i : I) (l : Matching I J) (q : ℚ) :=
  iter (weighted τ q l) (F i)

/-- The same sign works simultaneously for every scale and base point. -/
def Signed {X : Type*} [AddCommGroup X] (x y : X) : Prop := x = y ∨ x = -y

theorem Signed.refl {X : Type*} [AddCommGroup X] (x : X) : Signed x x := .inl rfl

theorem Signed.trans {X : Type*} [AddCommGroup X] {x y z : X}
    (h : Signed x y) (k : Signed y z) : Signed x z := by
  rcases h with rfl|e
  · exact k
  rcases k with rfl|d
  · exact .inr e
  exact .inl (by rw [e,d,neg_neg])

variable {F : Family I S B} (h : Relations F) (τ : J → S)

include h

theorem Relations.atom_perm (i : I) {l m : Matching I J} (hl : l.Perm m) :
    atom τ F i l = atom τ F i m := by
  induction hl with
  | nil => rfl
  | cons p he _ =>
    rcases p with ⟨j,t⟩
    funext q
    simp only [atom,weighted,raw]
    exact iter_perm ((he.map _).cons _) _
  | swap p q l =>
    rcases p with ⟨j,t⟩
    rcases q with ⟨k,s⟩
    funext c
    simp only [atom,weighted,raw,List.map_cons]
    rw [h.rational_exchange,iter_perm (List.Perm.swap _ _ _)]
  | trans _ _ ih ih' => exact ih.trans ih'

theorem Relations.switch (i j : I) (t : J) (l : Matching I J) :
    Signed (atom τ F i ((j,t)::l)) (atom τ F j ((i,t)::l)) := by
  right
  funext q
  exact h.iter_skew (raw τ l) i j (q • τ t)

omit h in
theorem lock (j : I) (t : J) {i k : I} {l m : Matching I J}
    (he : Signed (atom τ F i l) (atom τ F k m)) :
    Signed (atom τ F i ((j,t)::l)) (atom τ F k ((j,t)::m)) := by
  rcases he with e|e
  · have hh := congrFun e 1
    simp only [atom,weighted_one] at hh
    left
    funext q
    simp only [atom,weighted,iter,hh]
  have hh := congrFun e 1
  simp only [atom,weighted_one,Pi.neg_apply] at hh
  right
  funext q
  simp only [atom,weighted,iter,hh,diff_neg,Pi.neg_apply]

theorem Relations.pivot (i k : I) (l : Matching I J) (hk : k ∈ i :: l.map Prod.fst) :
    ∃ m : Matching I J, (i :: l.map Prod.fst).Perm (k :: m.map Prod.fst) ∧
      (l.map Prod.snd).Perm (m.map Prod.snd) ∧ Signed (atom τ F i l) (atom τ F k m) := by
  classical
  rcases List.mem_cons.mp hk with rfl|h'
  · exact ⟨l,List.Perm.refl _,List.Perm.refl _,Signed.refl _⟩
  obtain ⟨⟨j,t⟩,hj,e⟩ := List.mem_map.mp h'
  change j = k at e
  subst j
  let m := l.erase (k,t)
  have he : l.Perm ((k,t)::m) := List.perm_cons_erase hj
  refine ⟨(i,t)::m,?_,he.map Prod.snd,?_⟩
  · exact ((he.map Prod.fst).cons i).trans (List.Perm.swap _ _ _)
  rw [h.atom_perm τ i he]
  exact h.switch τ i k t m

theorem Relations.matching (i j : I) (l m : Matching I J)
    (hr : (i :: l.map Prod.fst).Perm (j :: m.map Prod.fst))
    (hc : (l.map Prod.snd).Perm (m.map Prod.snd)) :
    Signed (atom τ F i l) (atom τ F j m) := by
  classical
  induction m generalizing l i with
  | nil =>
    have e : l = [] := by simpa using hc.eq_nil
    subst l
    have hij : i = j := by simpa using hr
    subst i
    exact Signed.refl _
  | cons p m ih =>
    rcases p with ⟨k,t⟩
    have hk : k ∈ i :: l.map Prod.fst := hr.mem_iff.mpr (by simp)
    obtain ⟨s,hs,hs',he⟩ := h.pivot τ i k l hk
    have ht : t ∈ s.map Prod.snd := hs'.mem_iff.mp (hc.mem_iff.mpr (by simp))
    obtain ⟨⟨a,u⟩,ha,hu⟩ := List.mem_map.mp ht
    change u = t at hu
    subst u
    let r := s.erase (a,t)
    have hp : s.Perm ((a,t)::r) := List.perm_cons_erase ha
    have hr' : (k :: a :: r.map Prod.fst).Perm (j :: k :: m.map Prod.fst) :=
      ((hp.map Prod.fst).cons k).symm.trans (hs.symm.trans hr)
    have hc' : (t :: r.map Prod.snd).Perm (t :: m.map Prod.snd) :=
      (hp.map Prod.snd).symm.trans (hs'.symm.trans hc)
    have hi := ih a r (hr'.trans (List.Perm.swap _ _ _)).cons_inv hc'.cons_inv
    apply he.trans
    rw [h.atom_perm τ k hp]
    exact (h.switch τ k a t r).trans (lock τ k t hi)

end Nilsson.Affine.Edge
