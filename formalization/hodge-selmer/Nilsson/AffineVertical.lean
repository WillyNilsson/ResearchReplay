module

public import Nilsson.AffineSurvival
import Mathlib.Tactic.Abel

/-!
The vertical obstruction terms of th:latefull. Null terms are boundaries
of chains projecting to zero. A substitution commuting with all preceding
shears converts the horizontal correction into a vertical correction.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine
open Module exteriorPower Letter

variable {m : ℕ}

def boundaryMap (m : ℕ) : Chain m →ₗ[ℚ] D m where
  toFun := boundary
  map_add' := boundary_add
  map_smul' := boundary_smul

def nulls (m : ℕ) : Submodule ℚ (D m) := (higher m).map (boundaryMap m)

theorem null_G (i : Fin m) {x : D m} (hx : x ∈ filtration m 1) :
    dg i x ∈ nulls m := ⟨onG i x, higher_G i hx, boundary_G i x⟩

theorem null_K (i : Fin m) {x : D m} (hx : x ∈ filtration m 1) :
    dk i x ∈ nulls m := ⟨onK i x, higher_K i hx, boundary_K i x⟩

theorem survives_of_null (A : Chain m) (ha : boundary A ∈ nulls m) (r : ℕ) :
    Survives r A := by
  obtain ⟨B,hB,eB⟩ := (nulls m).neg_mem ha
  change boundary B = _ at eB
  exact ⟨B,hB,by rw [boundary_add,eB,add_neg_cancel]; exact (filtration _ _).zero_mem⟩

def replaceF (j l : Fin m) (a : Letter m) : Letter m :=
  if a = f j then h l else a

def verticalize (j l : Fin m) : V m →ₗ[ℚ] V m :=
  LinearMap.id + (φ (f j)).smulRight (e (h l) - e (f j))

def onExterior (j l : Fin m) := exteriorPower.map (m+2) (verticalize j l)

theorem verticalize_basis (j l : Fin m) (a : Letter m) :
    verticalize j l (e a) = e (replaceF j l a) := by
  rw [verticalize,LinearMap.add_apply,LinearMap.id_apply,LinearMap.smulRight_apply,eval]
  by_cases ha : a = f j
  · subst a
    simp [replaceF]
  simp [ha,Ne.symm ha,replaceF]

theorem verticalize_term (j l : Fin m) (w : Word m) :
    onExterior j l (term w) = term (replaceF j l ∘ w) := by
  rw [onExterior,term,term,map_apply_ιMulti]
  congr 1
  funext t
  exact verticalize_basis _ _ _

theorem verticalize_count (j l : Fin m) (w : Word m) :
    count (replaceF j l ∘ w) = count w := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply,replaceF]
  split
  · next ha => rw [ha]; rfl
  · rfl

theorem verticalize_compat (i j l : Fin m) (hij : i ≠ j) (x : D m) :
    onExterior j l (dg i x) = dg i (onExterior j l x) := by
  have he : (verticalize j l).comp (G i) = (G i).comp (verticalize j l) := by
    apply LinearMap.ext
    intro v
    have e : φ (f j) (G i v) = φ (f j) v := by
      change (φ (f j) + (if i = j then φ (o : Letter m) else 0) : Dual ℚ (V m)) v = _
      rw [ite_eq_right hij, add_zero]
    simp only [verticalize, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.smulRight_apply, e, map_add, map_sub, map_smul, G_h, G_f_other _ _ hij]
  rw [onExterior,dg,LinearMap.sub_apply,LinearMap.id_apply,map_sub,LinearMap.sub_apply,
    LinearMap.id_apply,← LinearMap.comp_apply,← map_comp,he,map_comp,LinearMap.comp_apply]

/-- Every mixed term with the fixed vertical slot hₗ, l ≤ i, is removable
by a succession of earlier generators. -/
theorem vertical_tail (l j i : Fin m) (hli : l ≤ i) (hij : i ≤ j) :
    onExterior j l (term (target i j j)) ∈ nulls m := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases h : i = l
    · subst i
      rw [verticalize_term,term]
      have he : (replaceF j l ∘ target l j j) (slot l) =
          (replaceF j l ∘ target l j j) (Fin.succ 0) := by
        simp only [target, Function.comp_apply, word_slot, word_one, replaceF]
        simp
      rw [(ιMulti ℚ (m+2)).map_eq_zero_of_eq _
        (i := slot l) (j := Fin.succ 0) (congrArg e he) (slot_ne_one l)]
      exact (nulls m).zero_mem
    let a := prev i
    have ha : a.val+1 = i.val := by
      have e : a.val = i.val-1 := rfl
      omega
    have haj : a ≠ j := by omega
    have lower := ih a (by omega) (by omega) (by omega)
    have hG := null_G a (x := onExterior j l (term (rung a j j) - term (target i j j)))
    have eq := congrArg (onExterior j l) (interior a i j j ha hij haj)
    rw [verticalize_compat a j l haj,map_add] at eq
    have hY : onExterior j l (term (rung a j j) - term (target i j j)) ∈ filtration m 1 := by
      rw [map_sub,verticalize_term,verticalize_term]
      apply (filtration _ _).sub_mem
      · apply term_mem
        rw [verticalize_count,weight_rung]
        omega
      · apply term_mem
        rw [verticalize_count,weight_target _ _ _ hij]
        omega
    have he := hG hY
    rw [eq] at he
    exact ((nulls m).add_mem_iff_right lower).mp he

theorem vertical_missing (l j : Fin m) (hl : l ≤ j) :
    term (missing j o (h l) (h j)) ∈ nulls m := by
  have hv := vertical_tail l j j hl le_rfl
  rw [verticalize_term, ← missing_top] at hv
  have eq : replaceF j l ∘ missing j o (f j) (h j) = missing j o (h l) (h j) := by
    apply word_ext
    · simp [missing,replaceF]
    · simp only [Function.comp_apply, missing, word_one, replaceF, ite_true]
    intro t
    simp [missing,replaceF]
    split <;> simp
  rwa [eq] at hv

/-- For the remaining adjacent case the parameter i is absent, so a
single predecessor correction is sufficient. -/
theorem adjacent_missing (i s : Fin m) (his : i.val+1 = s.val) :
    term (missing i o (h s) (h i)) ∈ nulls m := by
  let v := missing i o (f i) (h i)
  let w := missing i o (h s) (h i)
  let a := Function.update (e ∘ v) 0 (e o + e (f i))
  have hv : ιMulti ℚ (m+2) a = term v := by
    have e₀ : e o = (e ∘ v) 0 := rfl
    have e₁ : e (f i) = (e ∘ v) (Fin.succ 0) := rfl
    unfold a; rw [(ιMulti ℚ (m+2)).map_update_add, e₀, e₁,
      Function.update_eq_self, (ιMulti ℚ (m+2)).map_update_self _
        (Fin.succ_ne_zero (0 : Fin (m+1))).symm, add_zero]
    rfl
  have he : exteriorPower.map (m+2) (G i) (term v) =
      ιMulti ℚ (m+2) a + exteriorPower.map (m+2) (G i) (term w) := by
    rw [term,term,map_apply_ιMulti,map_apply_ιMulti]
    apply one_change _ (Fin.succ 0)
    · unfold a; rw [Function.update_of_ne (Fin.succ_ne_zero _)]
      change G i (e (f i)) = e (f i) + G i (e (h s))
      rw [G_f_next i s his,G_h]
    intro t
    refine Fin.cases (by intro _; simp only [Function.comp_apply, a,Function.update_self]
                          ; exact ⟨G_o i,(G_o i).symm⟩) (fun k => ?_) t
    refine Fin.cases (by simp) (fun j => ?_) k
    intro _
    have hf : G i (e (if j = i then h i else u j)) =
        e (if j = i then h i else u j) := by
      split
      · exact G_h _ _
      · next h => rw [G_u,ite_eq_right (Ne.symm h),add_zero]
    unfold a; rw [Function.update_of_ne (Fin.succ_ne_zero _)]
    exact ⟨hf,hf.symm⟩
  have hd : dg i (term v - term w) = term w := by
    rw [dg,LinearMap.sub_apply,LinearMap.id_apply,map_sub,he,hv]
    abel
  rw [← show dg i (term v - term w) = term (missing i o (h s) (h i)) from hd]
  apply null_G
  apply (filtration _ _).sub_mem
  · exact term_mem (by simp [v,missing_count,tangent])
  · exact term_mem (by simp [w,missing_count,tangent])

end Nilsson.Affine
