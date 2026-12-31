module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.FieldTheory.Finiteness

/-!
# Deleting coordinates of a system of linear equations

The minimum row-combination weight is the exact threshold for preserving full
row rank under arbitrary deletions. Under this threshold one can prescribe all
deleted coordinates in advance. We count the resulting solutions as well.
-/

public section

namespace Nilsson

open Matrix Module

variable {𝕜 : Type*} [Field 𝕜] {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ]

/-- Retain precisely the columns outside `D`. -/
def deleteCols (M : Matrix ι κ 𝕜) (D : Finset κ) :
    Matrix ι {j : κ // j ∉ D} 𝕜 := M.submatrix id Subtype.val

/-- A fixed deletion loses full row rank exactly when a nontrivial row
combination of the original matrix is supported in the deleted columns. -/
theorem delete_rank_iff (M : Matrix ι κ 𝕜) (D : Finset κ) :
    (deleteCols M D).rank = Fintype.card ι ↔
      ∀ c : ι → 𝕜, c ≠ 0 → ¬ Function.support (c ᵥ* M) ⊆ (D : Set κ) := by
  have vanish (c : ι → 𝕜) :
      c ᵥ* deleteCols M D = 0 ↔ Function.support (c ᵥ* M) ⊆ (D : Set κ) := by
    constructor
    · intro hz j hj
      by_contra h
      exact hj (congrFun hz ⟨j, h⟩)
    · intro h
      funext j
      exact not_ne_iff.mp (fun hne => j.property (h hne))
  have hr : (deleteCols M D).rank = Fintype.card ι ↔
      LinearIndependent 𝕜 (deleteCols M D).row := by
    rw [Matrix.rank_eq_finrank_span_row, linearIndependent_iff_card_eq_finrank_span]
    exact eq_comm
  rw [hr, ← Matrix.vecMul_injective_iff]
  constructor
  · intro hi c hc hs
    exact hc (hi ((vanish c).mpr hs |>.trans (Matrix.zero_vecMul _).symm))
  · intro h x y heq
    by_contra hne
    apply h (x - y) (sub_ne_zero.mpr hne)
    rw [← vanish, Matrix.sub_vecMul]
    exact sub_eq_zero.mpr heq

/-- The deletion criterion for one choice of columns. -/
theorem delete_rank_of_support (M : Matrix ι κ 𝕜) (D : Finset κ)
    (h : ∀ c : ι → 𝕜, c ≠ 0 → D.card < (Function.support (c ᵥ* M)).ncard) :
    (deleteCols M D).rank = Fintype.card ι := by
  apply (delete_rank_iff M D).mpr
  intro c hc hs
  exact (h c hc).not_ge ((Set.ncard_le_ncard hs).trans_eq (Set.ncard_coe_finset D))

/-- The support threshold is also necessary if all deletions of size at most
`d` must succeed. This includes the empty deletion. -/
theorem all_deletions_iff (M : Matrix ι κ 𝕜) (d : ℕ) :
    (∀ D : Finset κ, D.card ≤ d → (deleteCols M D).rank = Fintype.card ι) ↔
      ∀ c : ι → 𝕜, c ≠ 0 → d < (Function.support (c ᵥ* M)).ncard := by
  classical
  constructor
  · intro h c hc
    by_contra! hle
    rw [Set.ncard_eq_toFinset_card'] at hle
    exact ((delete_rank_iff _ _).mp (h _ hle) c hc)
      (fun _ hx => Set.mem_toFinset.mpr hx)
  · intro h D hD
    exact delete_rank_of_support M D (fun c hc => hD.trans_lt (h c hc))

/-- Prescribing deleted coordinates is compatible with every right-hand side. -/
theorem solve_with_prescribed (M : Matrix ι κ 𝕜) (D : Finset κ)
    (h : ∀ c : ι → 𝕜, c ≠ 0 → D.card < (Function.support (c ᵥ* M)).ncard)
    (b : ι → 𝕜) (a : D → 𝕜) :
    ∃ x : κ → 𝕜, M *ᵥ x = b ∧ ∀ j : D, x j.val = a j := by
  have hs := Matrix.mulVec_surjective_iff_rank_eq_card.mpr (delete_rank_of_support M D h)
  let A : Matrix ι D 𝕜 := M.submatrix id Subtype.val
  obtain ⟨y, hy⟩ := hs (b - A *ᵥ a)
  let x (j : κ) := if hj : j ∈ D then a ⟨j, hj⟩ else y ⟨j, hj⟩
  have hx (j : D) : x j.val = a j := by simp [x, j.property]
  have hy' (j : {j : κ // j ∉ D}) : x j.val = y j := by simp [x, j.property]
  refine ⟨x, ?_, hx⟩
  calc
    M *ᵥ x = A *ᵥ a + deleteCols M D *ᵥ y := by
      funext i
      rw [Pi.add_apply, Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum,
        Matrix.mulVec_apply_eq_sum, ← Fintype.sum_subtype_add_sum_subtype (· ∈ D)]
      simp only [hx, hy', A, deleteCols, Matrix.submatrix_apply, id_eq]
      rw [Subsingleton.elim (Subtype.fintype (fun j => j ∈ D)) (Finset.Subtype.fintype D)]
    _ = b := by rw [hy, add_sub_cancel]

/-- Over a finite field the number of solutions is independent both of the
right-hand side and of every prescribed value. -/
theorem count_with_prescribed [Finite 𝕜] (M : Matrix ι κ 𝕜) (D : Finset κ)
    (h : ∀ c : ι → 𝕜, c ≠ 0 → D.card < (Function.support (c ᵥ* M)).ncard)
    (b : ι → 𝕜) (a : D → 𝕜) :
    Nat.card {x : κ → 𝕜 // M *ᵥ x = b ∧ ∀ j : D, x j.val = a j} =
      Nat.card 𝕜 ^ (Fintype.card κ - (Fintype.card ι + D.card)) := by
  let L := M.mulVecLin.prod (LinearMap.funLeft 𝕜 𝕜 (Subtype.val : D → κ))
  have hs : Function.Surjective L := by
    rintro ⟨u, v⟩
    obtain ⟨x, hu, hv⟩ := solve_with_prescribed M D h u v
    exact ⟨x, Prod.ext hu (funext hv)⟩
  have hk := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_prod,
    Module.finrank_pi, Module.finrank_pi, Module.finrank_pi, Fintype.card_coe] at hk
  have hd : finrank 𝕜 (LinearMap.ker L) = Fintype.card κ - (Fintype.card ι + D.card) := by
    omega
  rw [← hd, ← Module.natCard_eq_pow_finrank (K := 𝕜) (V := LinearMap.ker L)]
  apply Nat.card_congr
  refine (Equiv.subtypeEquivRight ?_).trans
    (AddMonoidHom.fiberEquivKerOfSurjective (f := L.toAddMonoidHom) hs (b, a))
  intro x
  change _ ↔ L x = (b, a)
  exact ⟨fun ⟨hx, hx'⟩ => Prod.ext hx (funext hx'),
    fun hx => ⟨congrArg Prod.fst hx, congrFun (congrArg Prod.snd hx)⟩⟩

end Nilsson
