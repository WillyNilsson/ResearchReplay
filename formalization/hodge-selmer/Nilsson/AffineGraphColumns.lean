module

public import Nilsson.AffineWave
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
For arbitrary real initial positions, project their coordinates to
the rational span of the affine parameters. Wedging the graph columns
with the rational tangent coefficient preserves the latter exactly in
the first exterior quotient.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine

open Module exteriorPower Letter

variable {m : ℕ}

abbrev ColumnIndex (m : ℕ) := Option (Fin m)
abbrev Columns (m : ℕ) := ColumnIndex m → ℝ →ₗ[ℚ] ℚ
def parameters (τ : Fin m → ℝ) : ColumnIndex m → ℝ
  | none => 1
  | some i => τ i

def Retracts (τ : Fin m → ℝ) (P : Columns m) : Prop :=
  ∀ a b, P a (parameters τ b) = if a = b then 1 else 0

theorem retraction_exists (τ : Fin m → ℝ) (hτ : LinearIndependent ℚ (parameters τ)) :
    ∃ P : Columns m, Retracts τ P := by
  obtain ⟨L,hL⟩ := (Finsupp.linearCombination ℚ (parameters τ)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hτ)
  refine ⟨fun i => (Finsupp.lapply i).comp L, ?_⟩
  intro a b
  have he := DFunLike.congr_fun hL (Finsupp.single b 1)
  simp only [LinearMap.comp_apply,LinearMap.id_apply,Finsupp.linearCombination_single,
    one_smul] at he
  change L (parameters τ b) a = _
  simp [he,Finsupp.single_apply,eq_comm]

def embed (m : ℕ) : Tangent ℚ m →ₗ[ℚ] V m := LinearMap.pi fun l =>
  match l with
  | f j => LinearMap.proj (g j)
  | h i => LinearMap.proj (k i)
  | _ => 0

def column (P : Columns m) (x : N m) (a : ColumnIndex m) : Tangent ℚ m :=
  fun l => P a (x l)

def graphWord (P : Columns m) (x : N m) (v : Tangent ℚ m) : Fin (m+2) → V m :=
  word (e o + embed m (column P x none)) (embed m v)
    (fun i => e (u i) + embed m (column P x (some i)))

def graphMap (P : Columns m) (x : N m) : Tangent ℚ m →ₗ[ℚ] D m :=
  ((ιMulti ℚ (m+2) (M := V m)).toMultilinearMap.toLinearMap
    (graphWord P x 0) (Fin.succ 0)).comp (embed m)

theorem graph_apply (P : Columns m) (x : N m) (v : Tangent ℚ m) :
    graphMap P x v = ιMulti ℚ (m+2) (graphWord P x v) := by
  change ιMulti ℚ (m+2) (Function.update (graphWord P x 0) (Fin.succ 0) (embed m v)) = _
  congr 1
  apply word_ext
  · rw [Function.update_of_ne (Fin.succ_ne_zero _).symm]; rfl
  · rw [Function.update_self]; rfl
  intro i
  rw [Function.update_of_ne (slot_ne_one i)]
  rfl

theorem graph_parameter (P : Columns m) (x : N m) (v : Tangent ℚ m)
    (a : Axis m) (i j : Fin (m+2)) (hi : i ≠ Fin.succ 0) :
    φ (full o (dir a) i) (graphWord P x v j) = if i = j then 1 else 0 := by
  refine Fin.cases ?_ (fun t => ?_) i hi
  · intro _
    refine Fin.cases ?_ (fun s => ?_) j
    · simp [graphWord,full,embed,φ,e,LinearMap.pi_apply]
    refine Fin.cases ?_ (fun l => ?_) s
    · rw [ite_eq_right (Fin.succ_ne_zero _).symm]; rfl
    change φ o (graphWord P x v (slot l)) = if (0 : Fin (m+2)) = slot l then 1 else 0
    simp [graphWord,embed,φ,e,LinearMap.pi_apply,Ne.symm (slot_ne_zero l)]
  refine Fin.cases (by simp) (fun l _ => ?_) t
  change φ (u l) (graphWord P x v j) = if slot l = j then 1 else 0
  refine Fin.cases ?_ (fun s => ?_) j
  · simp [graphWord,embed,φ,e,LinearMap.pi_apply,slot_ne_zero]
  refine Fin.cases ?_ (fun z => ?_) s
  · rw [ite_eq_right (slot_ne_one l)]; rfl
  change φ (u l) (graphWord P x v (slot z)) = if slot l = slot z then 1 else 0
  simp [graphWord,embed,φ,e,Pi.single_apply,LinearMap.pi_apply,slot_inj]

theorem near_identity_det {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℚ) (p : ι)
    (h : ∀ i j, i ≠ p → M j i = if i = j then 1 else 0) : M.det = M p p := by
  rw [Matrix.det_apply,Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp only [Equiv.Perm.one_apply,map_one,one_smul]
    rw [Finset.prod_eq_single p]
    · intro i _ hi
      rw [h _ _ hi,ite_eq_left rfl]
    simp
  · intro σ _ hn
    have hu : ∃ i, i ≠ p ∧ i ≠ σ i := by
      by_contra! hh
      apply hn
      ext i
      by_cases hi : i = p
      · subst i
        by_contra he
        exact he (σ.injective (hh _ he).symm)
      exact (hh i hi).symm
    obtain ⟨i,hi,he⟩ := hu
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h i _ hi,ite_eq_right he]),smul_zero]
  simp

theorem graph_projection (P : Columns m) (x : N m) (v : Tangent ℚ m) (a : Axis m) :
    coeff (full o (dir a)) (graphMap P x v) = v a := by
  rw [graph_apply,coeff,alternatingMapToDual_apply_ιMulti,
    near_identity_det _ (Fin.succ 0)]
  · cases a <;> rfl
  exact graph_parameter P x v a

end Nilsson.Affine
