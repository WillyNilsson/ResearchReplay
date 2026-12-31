module

public import Nilsson.AffineCorrection
import Mathlib.Tactic.Abel

/-!
The initial term of each string. A single central correction removes the
mixed change of the constant parameter and the selected parameter.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine
open Module exteriorPower Letter

variable {m : ℕ}

def full (a b : Letter m) := word a b u
def missing (i : Fin m) (a b c : Letter m) :=
  word a b (fun t => if t = i then c else u t)

theorem swap_term (v w : Word m) (i j : Fin (m+2)) (hij : i ≠ j)
    (hi : w i = v j) (hj : w j = v i) (h : ∀ t, t ≠ i → t ≠ j → w t = v t) :
    term w = -term v := by
  have he : w = v ∘ Equiv.swap i j := by
    funext t
    by_cases hti : t = i
    · subst t; simp [hi]
    by_cases htj : t = j
    · subst t; simp [hj]
    simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hti htj, h t hti htj]
  rw [term,term,he]
  exact (ιMulti ℚ (m+2) (M := V m)).map_swap (e ∘ v) hij

theorem swap_full (a b : Letter m) : term (full a b) = -term (full b a) := by
  apply swap_term _ _ 0 (Fin.succ 0) (Fin.succ_ne_zero _).symm rfl rfl
  intro t
  refine Fin.cases (by simp) (fun i => ?_) t
  exact Fin.cases (by simp) (fun _ _ _ => rfl) i

theorem swap_missing (i : Fin m) (a b c : Letter m) :
    term (missing i a b c) = -term (missing i c b a) := by
  apply swap_term _ _ 0 (slot i) (slot_ne_zero i).symm
  · simp [missing]
  · simp [missing]
  intro t
  refine Fin.cases (by simp) (fun k => ?_) t
  refine Fin.cases (by intros; rfl) (fun l => ?_) k
  change _ → slot l ≠ slot i → missing i a b c (slot l) = missing i c b a (slot l)
  intro _ hl
  simp only [missing,word_slot,ite_eq_right (mt slot_inj.mpr hl)]

theorem missing_count (i : Fin m) (a b c : Letter m) :
    count (missing i a b c) = tangent a + (tangent b + tangent c) := by
  rw [missing,count_word]
  have e (t : Fin m) : tangent (if t = i then c else u t) =
      if t = i then tangent c else 0 := by split <;> rfl
  simp only [e]
  simp

/-- A central correction with zero projection is available whenever
a nonconstant parameter is missing. -/
theorem central (i : Fin m) (l : Letter m) (p : Fin m → Letter m)
    (hl : l ≠ o) (hp : ∀ t, p t ≠ o) :
    dk i (term (word o l p)) = term (word (h i) l p) := by
  rw [dk, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_iff_eq_add,
    add_comm (term _) (term _), term,term,map_apply_ιMulti]
  apply one_change _ 0
  · exact K_o _
  intro t
  refine Fin.cases (by simp) (fun k => ?_) t
  refine Fin.cases (by intro _; exact ⟨K_other _ _ hl,rfl⟩) (fun j => ?_) k
  intro _
  exact ⟨K_other _ _ (hp j),rfl⟩

theorem change_u (i : Fin m) (a b : Letter m) :
    ιMulti ℚ (m+2) (word (e a) (e b) (fun t => G i (e (u t)))) =
      term (full a b) + term (missing i a b (h i)) := by
  apply one_change _ (slot i)
  · simp [full,missing,G_u]
  intro t
  refine Fin.cases (by intro _; exact ⟨rfl,rfl⟩) (fun k => ?_) t
  refine Fin.cases (by intro _; exact ⟨rfl,rfl⟩) (fun j => ?_) k
  intro hj
  have e : j ≠ i := mt slot_inj.mpr hj
  simp only [Function.comp_apply, full, missing, show j.succ.succ = slot j from rfl,
    word_slot, G_u, ite_eq_right e, ite_eq_right (Ne.symm e), add_zero, and_self]

theorem head_change (i : Fin m) (b : Letter m) (hb : G i (e b) = e b) :
    dg i (term (full o b)) =
      term (missing i o b (h i)) + term (full (f i) b) +
        term (missing i (f i) b (h i)) := by
  have he : exteriorPower.map (m+2) (G i) (term (full o b)) =
      ιMulti ℚ (m+2) (word (e o) (e b) (fun t => G i (e (u t)))) +
      ιMulti ℚ (m+2) (word (e (f i)) (e b) (fun t => G i (e (u t)))) := by
    rw [term, map_apply_ιMulti]
    apply one_change _ 0
    · exact G_o _
    intro t
    refine Fin.cases (by simp) (fun k => ?_) t
    exact Fin.cases (by intro _; exact ⟨hb,rfl⟩) (fun _ _ => ⟨rfl,rfl⟩) k
  rw [dg,LinearMap.sub_apply,LinearMap.id_apply,he,change_u,change_u]
  abel

theorem missing_top (j k : Fin m) :
    missing j o (f k) (h j) = target j j k := by
  unfold missing target
  congr 1
  funext t
  simp [row,show ¬(j < t ∧ t ≤ j) by omega]

/-- Initial contribution for any fixed coefficient b. -/
def start (j : Fin m) (b : Letter m) : Chain m :=
  onG j (term (full o b)) + onK j (term (missing j o b (f j)))

theorem start_boundary (j : Fin m) (b : Letter m) (hb : b ≠ o) (fix : G j (e b) = e b) :
    boundary (start j b) = term (missing j o b (h j)) + term (full (f j) b) := by
  have he : dk j (term (missing j o b (f j))) = term (missing j (h j) b (f j)) := by
    apply central _ _ _ hb
    intro t
    split <;> simp
  rw [start,boundary_add,boundary_G,boundary_K,head_change j b fix,he,
    swap_missing j (h j) b (f j)]
  abel

theorem start_horizontal (j k : Fin m) (ok : j ≠ k ∨ j.val+1 = m) :
    boundary (start j (f k)) = term (target j j k) + term (full (f j) (f k)) := by
  have fix : G j (e (f k)) = e (f k) := by
    by_cases eq : j = k
    · have h := ok.resolve_left (not_not.mpr eq)
      subst k; exact G_f_last j h
    exact G_f_other _ _ eq
  rw [start_boundary j _ (by simp) fix, missing_top]

end Nilsson.Affine
