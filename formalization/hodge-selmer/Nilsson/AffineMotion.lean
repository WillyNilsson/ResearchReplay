module

public import Nilsson.AffineGraphColumns

/-!
Parallel transport of graph coefficients under straight motions and
the two kinds of deck generators. A straight motion may have any real
length and start at any point in the developing space.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine

open Module exteriorPower Letter

variable {m : ℕ}

theorem shift_slots {ι X Y : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    (b : AlternatingMap ℚ X Y ι) (p : ι) (v w : ι → X) (hp : v p = w p)
    (h : ∀ i, ∃ c : ℚ, v i = w i + c • w p) : b v = b w := by
  have aux (s : Finset ι) (u : ι → X)
      (hu : u p = w p) (he : ∀ i, ∃ c : ℚ, u i = w i + c • w p)
      (hout : ∀ i ∉ s, u i = w i) : b u = b w := by
    induction s using Finset.induction_on generalizing u with
    | empty => rw [show u = w from funext fun i => hout i (by simp)]
    | insert i s hi ih =>
      let z := Function.update u i (w i)
      have hz : z p = w p := by
        by_cases e : p = i
        · subst i; simp [z]
        simpa [z,e] using hu
      have hb : b z = b w := by
        apply ih z hz
        · intro j
          by_cases e : j = i
          · subst j; exact ⟨0,by simp [z]⟩
          simpa [z,e] using he j
        intro j hj
        by_cases e : j = i
        · subst j; simp [z]
        simpa [z,e] using hout j (by simp [e,hj])
      by_cases eq : u i = w i
      · simpa only [z, ← eq, Function.update_eq_self] using hb
      have hip : i ≠ p := by rintro rfl; exact eq hu
      obtain ⟨c,hc⟩ := he i
      rw [← hb]
      conv_lhs => rw [← Function.update_eq_self i u,hc]
      rw [b.map_update_add,b.map_update_smul,← hu,b.map_update_self _ hip,smul_zero,add_zero]
  exact aux Finset.univ v hp h (by simp)

def straight (x : N m) (t : ℝ) (v : Tangent ℚ m) : N m :=
  fun l => x l + (v l : ℝ) * t

theorem column_straight (P : Columns m) (x : N m) (t : ℝ) (v : Tangent ℚ m)
    (a : ColumnIndex m) : column P (straight x t v) a =
      column P x a + P a t • v := by
  funext l
  simp only [column,straight,← Rat.smul_def,map_add,map_smul,Pi.add_apply,Pi.smul_apply]
  rw [smul_eq_mul,smul_eq_mul,mul_comm]

theorem graph_straight (P : Columns m) (x : N m) (t : ℝ) (v : Tangent ℚ m) :
    graphMap P (straight x t v) v = graphMap P x v := by
  rw [graph_apply,graph_apply]
  refine shift_slots _ (Fin.succ 0) _ _ ?_ ?_
  · rfl
  intro i
  refine Fin.cases ⟨P none t,?_⟩ (fun j => ?_) i
  · simp only [graphWord,word_zero,word_one,column_straight,map_add,map_smul,add_assoc]
  refine Fin.cases ⟨0,by rw [zero_smul,add_zero]; rfl⟩ (fun l => ?_) j
  refine ⟨P (some l) t,?_⟩
  change graphWord P (straight x t v) v (slot l) = graphWord P x v (slot l) + _
  simp only [graphWord,word_slot,word_one,column_straight,map_add,map_smul,add_assoc]

def deckG (τ : Fin m → ℝ) (i : Fin m) (x : N m) := tangentAction (g i) x + displacement τ i

def deckK (i : Fin m) (x : N m) := x + axis (k i)

def shiftG (i : Fin m) (v : Tangent ℚ m) := v + shear (g i) v

theorem embed_G (i : Fin m) (v : Tangent ℚ m) :
    G i (embed m v) = embed m (shiftG i v) := by
  ext l
  cases l <;> simp only [G, LinearMap.pi_apply, LinearMap.add_apply, eval_ite,
      LinearMap.zero_apply, φ, LinearMap.proj_apply,embed,shiftG,Pi.add_apply,
      shear_g,shear_gk] <;> simp

theorem embed_K (i : Fin m) (v : Tangent ℚ m) : K i (embed m v) = embed m v := by
  ext l
  cases l <;> simp only [K, LinearMap.pi_apply, LinearMap.add_apply, eval_ite,
      LinearMap.zero_apply, φ, LinearMap.proj_apply,embed]; simp

theorem retract_one {τ : Fin m → ℝ} {P : Columns m} (hp : Retracts τ P) (a : ColumnIndex m) :
    P a 1 = if a = none then 1 else 0 := hp a none

theorem retract_tau {τ : Fin m → ℝ} {P : Columns m} (hp : Retracts τ P) (a : ColumnIndex m)
    (i : Fin m) : P a (τ i) = if a = some i then 1 else 0 := hp a (some i)

theorem column_G {τ : Fin m → ℝ} {P : Columns m} (hp : Retracts τ P)
    (i : Fin m) (x : N m) (a : ColumnIndex m) :
    embed m (column P (deckG τ i x) a) = G i (embed m (column P x a)) +
      (if a = none then e (f i) else 0) + (if a = some i then e (h i) else 0) := by
  rw [embed_G]
  ext l
  cases l with
  | f j =>
    change P a (deckG τ i x (g j)) = _
    rw [deckG,Pi.add_apply,action_g,displacement_g,map_add]
    simp only [Pi.add_apply,embed,LinearMap.pi_apply,LinearMap.proj_apply,shiftG,shear_g]
    split_ifs <;> simp_all [e,column,retract_one hp,eq_comm]
  | h j =>
    change P a (deckG τ i x (k j)) = _
    rw [deckG,Pi.add_apply,action_kg,displacement_k,map_add,map_add]
    simp only [Pi.add_apply,embed,LinearMap.pi_apply,LinearMap.proj_apply,shiftG,shear_gk]
    split_ifs <;> simp_all [e,column,retract_tau hp,eq_comm]
  | o | u _ =>
    split_ifs <;> simp [e,embed,LinearMap.pi_apply]

theorem column_K {τ : Fin m → ℝ} {P : Columns m} (hp : Retracts τ P)
    (i : Fin m) (x : N m) (a : ColumnIndex m) :
    embed m (column P (deckK i x) a) = embed m (column P x a) +
      (if a = none then e (h i) else 0) := by
  ext l
  cases l <;> simp only [embed,LinearMap.pi_apply,LinearMap.proj_apply,column,
    deckK,Pi.add_apply,axis_apply,map_add]
  all_goals split_ifs <;> simp_all [e,k,g,retract_one hp,eq_comm]

theorem graph_G {τ : Fin m → ℝ} {P : Columns m} (hp : Retracts τ P)
    (i : Fin m) (x : N m) (v : Tangent ℚ m) :
    exteriorPower.map (m+2) (G i) (graphMap P x v) =
      graphMap P (deckG τ i x) (shiftG i v) := by
  rw [graph_apply,graph_apply,map_apply_ιMulti]
  congr 1
  apply word_ext
  · simp [graphWord,column_G hp,add_assoc,add_comm,add_left_comm]
  · exact embed_G _ _
  intro j
  simp [graphWord,column_G hp,G_u,eq_comm,add_assoc,add_comm]

theorem graph_K {τ : Fin m → ℝ} {P : Columns m} (hp : Retracts τ P)
    (i : Fin m) (x : N m) (v : Tangent ℚ m) :
    exteriorPower.map (m+2) (K i) (graphMap P x v) = graphMap P (deckK i x) v := by
  rw [graph_apply,graph_apply,map_apply_ιMulti]
  congr 1
  apply word_ext
  · simp [graphWord,column_K hp,embed_K,add_assoc,add_comm,add_left_comm]
  · exact embed_K _ _
  intro j
  simp [graphWord,column_K hp,embed_K,K_other _ (u j) (by simp)]

end Nilsson.Affine
