module

public import Nilsson.Threshold
public import Nilsson.Resample
public import Nilsson.Expand
public import Nilsson.Control

/-! The distinguished pair estimate on the actual product of alternating spaces.
The tuple used for the unrestricted density may be dependent. -/
@[expose] public section
noncomputable section
namespace Nilsson.Obstruction
open scoped Classical
variable {I : Type*} [DecidableEq I] (D W : I → Type*) [∀ i, LinearOrder (D i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]

abbrev Output := ∀ i, Controls W →ₗ[F] Controls W →ₗ[F] Form F (W i)

def low (b : Output W) (s : Pattern D) (r : ℕ) (v : ∀ i, D i → W i) : Prop :=
  rk (cut (combination D W b s v) (allowed D W v)) ≤ r

section Vary
variable (i : I) (a d : D i) (z : Rest D W i a d)

def vary (x y : W i) : ∀ k, D k → W k :=
  (Equiv.piSplitAt i (fun k => D k → W k)).symm
    ((fun j => if h : j = a then x else if g : j = d then y else
      fixed D W i a d z ⟨j,h,g⟩), fun k => (z.1 k).val)

theorem vary_a (x y : W i) : vary D W i a d z x y i a = x := by
  simp [vary, Equiv.piSplitAt]

theorem vary_d (h : a < d) (x y : W i) : vary D W i a d z x y i d = y := by
  simp [vary, Equiv.piSplitAt, h.ne']

theorem vary_other (x y : W i) (j : D i) (hj : j ≠ a) (hj' : j ≠ d) :
    vary D W i a d z x y i j = fixed D W i a d z ⟨j,hj,hj'⟩ := by
  simp [vary, Equiv.piSplitAt, hj, hj']

theorem vary_out (x y : W i) (k : I) (hk : k ≠ i) (j : D k) :
    vary D W i a d z x y k j = (z.1 ⟨k,hk⟩).val j := by
  simp [vary, Equiv.piSplitAt, hk]

theorem vary_split (had : a < d)
    (p : {p : W i × W i // IndependentPair (fixed D W i a d z) p}) :
    (fun k => ((splitPair D W i a d had).symm ⟨z,p⟩ k).val) =
      vary D W i a d z p.val.1 p.val.2 := by
  funext k j
  by_cases hk : k = i
  · subst k
    by_cases hj : j = a
    · subst j
      rw [vary_a, splitPair_symm_a]
    by_cases hj' : j = d
    · subst j
      rw [vary_d D W i a d z had, splitPair_symm_b]
    rw [vary_other D W i a d z _ _ j hj hj', splitPair_symm_other D W i a d had z p j hj hj']
  · rw [vary_out D W i a d z _ _ k hk, splitPair_symm_component D W i a d had z p k hk]

theorem vary_mem (had : a < d) (x y : W i) (B : Form F (W i))
    (h₁ : ∀ t, B x t = 0) (h₂ : ∀ t, B y t = 0)
    (h₃ : ∀ t, B t x = 0) (h₄ : ∀ t, B t y = 0)
    (h₅ : ∀ j t, B (fixed D W i a d z j) t = 0)
    (h₆ : ∀ j t, B t (fixed D W i a d z j) = 0) :
    insertForm W i B ∈ allowed D W (vary D W i a d z x y) := by
  apply insertForm_mem
  · intro j t
    by_cases h : j = a
    · subst j; rw [vary_a, h₁]
    by_cases h' : j = d
    · subst j; rw [vary_d D W i a d z had, h₂]
    rw [vary_other D W i a d z _ _ j h h', h₅]
  · intro j t
    by_cases h : j = a
    · subst j; rw [vary_a, h₃]
    by_cases h' : j = d
    · subst j; rw [vary_d D W i a d z had, h₄]
    rw [vary_other D W i a d z _ _ j h h', h₆]

end Vary

variable [Fintype I] [∀ i, Fintype (D i)] [∀ i, Fintype (W i)]

theorem slice_rank (b : Output W) (hs : ∀ i A B, b i A B = b i B A)
    (hd : ∀ i A, b i A A = (A i).val) (s : Pattern D)
    (i : I) (a d : D i) (had : a < d) (ht : (⟨i,⟨(a,d),had⟩⟩ : Entry D) ∈ s.val)
    (z : Rest D W i a d) (r L : ℕ) (hl : Fits (Fin (4*r+1)) L)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hsize : (2:ℝ)^(Fintype.card (Other a d) + (2*L+2)) / Fintype.card (W i) < δ ^ (2^(2*L))) :
    Box.density (fun p : W i × W i =>
      low D W b s r (vary D W i a d z p.1 p.2)) < δ := by
  let v := vary D W i a d z
  obtain ⟨row,col,hS⟩ := combination_expand D W b s i a d had ht v
    (vary_a D W i a d z) (vary_d D W i a d z had)
    (fun x y j h g => (vary_other D W i a d z x y j h g).trans
      (vary_other D W i a d z 0 0 j h g).symm)
    (fun x y k h j => (vary_out D W i a d z x y k h j).trans
      (vary_out D W i a d z 0 0 k h j).symm)
  exact pair_rank r L hl _ (fixed_independent D W i a d z) (insertForm W i) (b i)
    (hs i) (by intro A x y; rw [hd, insertForm_apply])
    (fun x y => combination D W b s (v x y)) row col hS
    (fun x y => allowed D W (v x y)) (vary_mem D W i a d z had) δ hδ hsize

end Nilsson.Obstruction
