module

public import Nilsson.RecognitionAdjunction

/-! Any nondegenerate system of subspaces stable under the indicated
operations has projections compatible with all the tensor equations. -/
@[expose] public section
noncomputable section
namespace Nilsson.Recognition
open Module LinearMap Matrix

variable {I K A B : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]
variable [Fintype I] [DecidableEq I] {m n : ℕ}

abbrev Spaces (K I : Type*) [Field K] := ∀ n : ℕ, Submodule K (Tensor K I n)
variable (D : Family K I) (G : Matrix I I K) (U : Spaces K I)

structure Stable : Prop where
  unit : (1 : Tensor K I 0) ∈ U 0
  shuffle : ∀ n (e : Equiv.Perm (Fin n)), ∀ z ∈ U n, perm e z ∈ U n
  insert : ∀ m n, ∀ x ∈ U m, ∀ v ∈ D n, join x v ∈ U (m+n)
  contract : ∀ m n, ∀ y ∈ U (m+n), ∀ v ∈ D n, cap G v y ∈ U m

def Restricted : Prop := ∀ n, Regular (beta G n) (U n)

variable (h : Restricted G U)

def proj (n : ℕ) := project (beta G n) (U n) (h n)

def moments : System K I := fun n => LinearMap.toMatrix' (proj G U h n)

theorem proj_perm (hs : Stable D G U) (x : Tensor K I n) (e : Equiv.Perm (Fin n)) :
    proj G U h n (perm e x) = perm e (proj G U h n x) := by
  apply project_eq
  · exact hs.shuffle _ _ _ (project_mem _ _ _ x)
  intro y hy
  rw [← beta_perm,← beta_perm]
  exact project_test _ _ _ _ _ (hs.shuffle _ _ y hy)

theorem proj_join (hs : Stable D G U) (x : Tensor K I m) (v : Tensor K I n) (hv : v ∈ D n) :
    proj G U h (m+n) (join x v) = join (proj G U h m x) v := by
  apply project_eq
  · exact hs.insert m n _ (project_mem _ _ _ x) v hv
  intro y hy
  rw [beta_join,beta_join]
  exact project_test _ _ _ _ _ (hs.contract m n y hy v hv)

omit [Fintype I] in
theorem perm_single (j : Word I n) (e : Equiv.Perm (Fin n)) :
    perm e.symm (Pi.single j (1:K)) = Pi.single (j ∘ e) (1:K) := by
  ext i
  have he : i ∘ e.symm = j ↔ i = j ∘ e := by
    constructor
    · rintro rfl
      simp only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
    · rintro rfl
      simp only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
  simp only [perm,Pi.single_apply,he]

theorem symmetric (hs : Stable D G U) : Symmetric (moments G U h) := by
  intro n e i j
  rw [moments,LinearMap.toMatrix'_apply,LinearMap.toMatrix'_apply,
    ← perm_single,proj_perm D G U h hs]
  simp only [perm,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]

theorem inserts (hs : Stable D G U) : Inserts D (moments G U h) := by
  intro m n v hv i j a
  rw [← mulVec_join_single,moments,LinearMap.toMatrix'_mulVec,proj_join D G U h hs _ _ hv,
    join_apply,moments,LinearMap.toMatrix'_apply]

end Nilsson.Recognition

