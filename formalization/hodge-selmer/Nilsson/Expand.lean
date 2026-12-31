module

public import Nilsson.Cross

/-!
# Isolating one entry of a nonempty Selmer combination

On varying two coordinates a < d, there is exactly one selected entry
that can involve both. Each remaining term depends on one input at most.
The other blocks can have different underlying spaces and index sets.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Obstruction
open scoped Classical

variable {I V : Type*}

abbrev Entry (D : I → Type*) [∀ i, LinearOrder (D i)] :=
  Σ i, {p : D i × D i // p.1 < p.2}

abbrev Pattern (D : I → Type*) [∀ i, LinearOrder (D i)] :=
  {s : Finset (Entry D) // s.Nonempty}

variable (D W : I → Type*) [∀ i, LinearOrder (D i)] [∀ i, AddCommGroup (W i)]
  [∀ i, Module F (W i)] [AddCommGroup V] [Module F V]

def combination (b : ∀ i, V →ₗ[F] V →ₗ[F] Form F (W i))
    (s : Pattern D) (v : ∀ i, D i → W i) : Form F V :=
  ∑ t ∈ s.val, crossEval (b t.1) (v t.1 t.2.val.1) (v t.1 t.2.val.2)

/-- The chosen entry contributes precisely the mixed term, with all
other contributions absorbed into two unrestricted single-variable forms. -/
theorem combination_expand (b : ∀ i, V →ₗ[F] V →ₗ[F] Form F (W i))
    (s : Pattern D) (i : I) (a d : D i) (had : a < d)
    (ht : (⟨i,⟨(a,d),had⟩⟩ : Entry D) ∈ s.val)
    (v : W i → W i → ∀ k, D k → W k)
    (ha : ∀ x y, v x y i a = x) (hd : ∀ x y, v x y i d = y)
    (ho : ∀ x y j, j ≠ a → j ≠ d → v x y i j = v 0 0 i j)
    (hf : ∀ x y k, k ≠ i → ∀ j, v x y k j = v 0 0 k j) :
    ∃ row col : W i → Form F V, ∀ x y A B,
      combination D W b s (v x y) A B = b i A B x y + row x A B + col y A B := by
  let t₀ : Entry D := ⟨i,⟨(a,d),had⟩⟩
  let term (x y : W i) (t : Entry D) :=
    crossEval (b t.1) (v x y t.1 t.2.val.1) (v x y t.1 t.2.val.2)
  let rest := s.val.erase t₀
  let row := fun x => ∑ t ∈ rest, term x 0 t
  let col := fun y => ∑ t ∈ rest, (term 0 y t - term 0 0 t)
  have fixedD (x y : W i) (j : D i) (hj : j ≠ d) : v x y i j = v x 0 i j := by
    by_cases h : j = a
    · rw [h, ha, ha]
    rw [ho x y j h hj, ho x 0 j h hj]
  have fixedA (x y : W i) (j : D i) (hj : j ≠ a) : v x y i j = v 0 y i j := by
    by_cases h : j = d
    · rw [h, hd, hd]
    rw [ho x y j hj h, ho 0 y j hj h]
  have keep (A B : Form F V) : A = A+(B-B) := by
    ext r s
    change A r s = A r s + (B r s - B r s)
    rw [sub_self,add_zero]
  have swap (A B : Form F V) : A = B+(A-B) := by
    ext r s
    change A r s = B r s + (A r s - B r s)
    rw [add_sub_cancel]
  have separate (x y : W i) (t : Entry D) (h : t ∈ rest) :
      term x y t = term x 0 t + (term 0 y t - term 0 0 t) := by
    have hne := (Finset.mem_erase.mp h).1
    rcases t with ⟨k,⟨⟨l,r⟩,hlr⟩⟩
    change l < r at hlr
    by_cases hk : k = i
    · subst k
      dsimp only [term]
      by_cases hA : l = a ∨ r = a
      · have hL : l ≠ d := by
          intro hld
          rcases hA with hla | hra
          · exact had.ne (hla.symm.trans hld)
          · exact had.asymm (hld ▸ hra ▸ hlr)
        have hR : r ≠ d := by
          intro hrd
          rcases hA with hla | hra
          · subst l; subst r; exact hne rfl
          · exact had.ne (hra.symm.trans hrd)
        rw [fixedD x y l hL, fixedD x y r hR, fixedD 0 y l hL, fixedD 0 y r hR]
        exact keep _ _
      have hL : l ≠ a := fun h => hA (Or.inl h)
      have hR : r ≠ a := fun h => hA (Or.inr h)
      rw [fixedA x y l hL, fixedA x y r hR, fixedA x 0 l hL, fixedA x 0 r hR]
      exact swap _ _
    · dsimp only [term]
      rw [hf x y k hk l, hf x y k hk r, hf x 0 k hk l, hf x 0 k hk r,
        hf 0 y k hk l, hf 0 y k hk r]
      exact keep _ _
  have total (x y : W i) :
      combination D W b s (v x y) = crossEval (b i) x y + row x + col y := by
    change (∑ t ∈ s.val, term x y t) = _
    rw [← Finset.add_sum_erase s.val _ (show t₀ ∈ s.val from ht), add_assoc]
    have h₀ : term x y t₀ = crossEval (b i) x y := by dsimp [term, t₀]; rw [ha,hd]
    rw [h₀]
    congr 1
    unfold row col
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (separate x y)
  refine ⟨row, col, fun x y A B => ?_⟩
  rw [total]
  rfl

end Nilsson.Obstruction

#print axioms Nilsson.Obstruction.combination_expand
