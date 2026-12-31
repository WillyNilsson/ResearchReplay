module

public import Nilsson.AffineDifferenceRank

/-!
For any spanning list of translation parameters, a solution to the
edge relations is determined by the constant terms and the admissible
differences with a single rationally scaled parameter. This reduction
applies integrally, with no division in the target.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine.Edge

variable {I S B J : Type*} [DecidableEq I] [AddCommGroup S] [Module ℚ S] [AddCommGroup B]

def unscaled (τ : J → S) (l : List (I × S)) : Prop :=
  ∀ x ∈ l, x.2 ∈ Set.range τ

def scaled (τ : J → S) (l : List (I × S)) : Prop :=
  ∀ x ∈ l, ∃ (q : ℚ) (j : J), x.2 = q • τ j

def basic (τ : J → S) : List (I × S) → Prop
  | [] => True
  | (_,a)::l => (∃ (q : ℚ) (j : J), a = q • τ j) ∧ unscaled τ l

def admissible (τ : J → S) (i : I) (l : List (I × S)) : Prop :=
  basic τ l ∧ (i :: l.map Prod.fst).Nodup ∧ LinearIndependent ℚ (increments l)

variable {f g : Family I S B} (hf : Relations f) (hg : Relations g)
    {τ : J → S} (test : ∀ i l, admissible τ i l → iter l (f i) 0 = iter l (g i) 0)

include hf hg test

theorem Relations.on_basic (i : I) (l : List (I × S)) (h : basic τ l) :
    iter l (f i) 0 = iter l (g i) 0 := by
  by_cases hn : iter l (f i) ≠ 0
  · exact test _ _ ⟨h,(hf.distinct l i hn).1,hf.independent l i hn⟩
  by_cases hm : iter l (g i) ≠ 0
  · exact test _ _ ⟨h,(hg.distinct l i hm).1,hg.independent l i hm⟩
  rw [not_not.mp hn,not_not.mp hm]

theorem Relations.collect (i j : I) (l : List (I × S)) (hl : scaled τ l)
    (t : List (I × S)) (ht : unscaled τ t) (q : ℚ) (u : J) :
    iter ((j,q • τ u)::(l ++ t)) (f i) 0 = iter ((j,q • τ u)::(l ++ t)) (g i) 0 := by
  induction l generalizing q t with
  | nil => exact hf.on_basic hg test _ _ ⟨⟨q,u,rfl⟩,ht⟩
  | cons p l ih =>
    rcases p with ⟨k,a⟩
    obtain ⟨c,b,e⟩ := hl (k,a) List.mem_cons_self
    change a = c • τ b at e
    subst a
    have hl' : scaled τ l := fun x hx => hl _ (List.mem_cons_of_mem _ hx)
    have ht' : unscaled τ ((k,τ b)::t) := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨b,rfl⟩
      exact ht _ hx
    simp only [List.cons_append]
    rw [← hf.rational_exchange,← hg.rational_exchange,smul_smul]
    have he := ih hl' _ ht' (c*q)
    rw [iter_perm (List.perm_middle.cons _),iter_perm (List.perm_middle.cons _)] at he
    exact he

theorem Relations.on_scaled (i : I) (l : List (I × S)) (h : scaled τ l) :
    iter l (f i) 0 = iter l (g i) 0 := by
  cases l with
  | nil => exact hf.on_basic hg test i [] trivial
  | cons p l =>
    rcases p with ⟨j,a⟩
    obtain ⟨c,b,e⟩ := h (j,a) List.mem_cons_self
    change a = c • τ b at e
    subst a
    have hl : scaled τ l := fun x hx => h _ (List.mem_cons_of_mem _ hx)
    simpa using hf.collect hg test i j l hl [] (by simp [unscaled]) c b

theorem Relations.reduce (hτ : Submodule.span ℚ (Set.range τ) = ⊤)
    (i : I) (l t : List (I × S)) (ht : scaled τ t) :
    iter (l ++ t) (f i) 0 = iter (l ++ t) (g i) 0 := by
  induction l generalizing t with
  | nil => exact hf.on_scaled hg test i t ht
  | cons p l ih =>
    rcases p with ⟨j,a⟩
    have ha : a ∈ Submodule.span ℚ (Set.range τ) := by rw [hτ]; trivial
    suffices ∀ q : ℚ, iter ((j,q • a)::(l ++ t)) (f i) 0 =
        iter ((j,q • a)::(l ++ t)) (g i) 0 by simpa using this 1
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b,rfl⟩ := hx
      intro q
      have hh : scaled τ ((j,q • τ b)::t) := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact ⟨q,b,rfl⟩
        exact ht _ hz
      have he := ih _ hh
      rw [iter_perm List.perm_middle,iter_perm List.perm_middle] at he
      exact he
    | zero =>
      intro q
      rw [smul_zero]
      have he (v : Family I S B) : diff j 0 (v i) = 0 := by funext p; simp [diff,unit]
      rw [iter_push,iter_push,he,he]
    | add x y _ _ hx hy =>
      intro q
      rw [smul_add,hf.iter_increment,hg.iter_increment,Pi.add_apply,Pi.add_apply,hx,hy]
    | smul c x _ hx =>
      intro q
      rw [smul_smul,hx]

theorem Relations.basis_unique [Fintype I] [Module.Finite ℚ S]
    (hτ : Submodule.span ℚ (Set.range τ) = ⊤) : f = g := by
  apply hf.uniqueness hg
  intro i l _
  simpa using hf.reduce hg test hτ i l [] (by simp [scaled])

end Nilsson.Affine.Edge
