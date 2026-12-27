import Cube.CoverBound
import Cube.Support

/-! The finite lower bound for embeddings into transportation-cost spaces. -/

namespace Cube

open Finset Submodule Module
open scoped Classical

noncomputable section

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M] [MetricSpace M]

def signOf (A : Finset ι) : ι → ℝ := fun i => if i ∈ A then -1 else 1

/-- All cube signs modulo their common negation. -/
def normals (o : ι) : Finset (ι → ℝ) :=
  ((univ.erase o).powerset).image signOf

variable {s : ι → ℝ} {o : ι}

omit [Fintype ι] in
theorem signOf_injective : Function.Injective (signOf (ι := ι)) := by
  intro A B he
  ext i
  have h := congrFun he i
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp_all [signOf] <;> norm_num at h

theorem card_normals (o : ι) : (normals o).card = 2 ^ (Fintype.card ι - 1) := by
  rw [normals, card_image_of_injective _ signOf_injective, card_powerset,
    card_erase_of_mem (mem_univ _), card_univ]

theorem mem_normals : s ∈ normals o ↔ Sign s ∧ s o = 1 := by
  constructor
  · intro hs
    obtain ⟨A, ha, rfl⟩ := mem_image.mp hs
    have ho : o ∉ A := fun h => (mem_erase.mp ((mem_powerset.mp ha) h)).1 rfl
    refine ⟨fun i => ?_, by simp [signOf, ho]⟩
    by_cases h : i ∈ A <;> simp [signOf, h]
  · rintro ⟨hs, ho⟩
    let A := univ.filter fun i => s i = -1
    refine mem_image.mpr ⟨A, mem_powerset.mpr ?_, ?_⟩
    · intro i hi
      refine mem_erase.mpr ⟨?_, mem_univ _⟩
      intro he
      subst i
      norm_num [A, ho] at hi
    · funext i
      rcases hs i with h | h <;> norm_num [signOf, A, h]

theorem sign_mem_span (o : ι) (hs : Sign s) : s ∈ span ℝ (normals o : Set (ι → ℝ)) := by
  rcases hs o with h | h
  · exact subset_span (mem_normals.mpr ⟨hs, h⟩)
  · rw [← neg_neg s]
    exact neg_mem (subset_span (mem_normals.mpr ⟨hs.neg, by simp [h]⟩))

theorem normals_span (o : ι) : span ℝ (normals o : Set (ι → ℝ)) = ⊤ := by
  apply top_unique
  rw [← (Pi.basisFun ℝ ι).span_eq]
  refine span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  let v : ι → ℝ := fun j => if j = i then -1 else 1
  have hv : Sign v := by
    intro j
    by_cases h : j = i <;> simp [v, h]
  have hw : Sign (fun _ : ι => 1) := fun _ => Or.inl rfl
  have he : Pi.basisFun ℝ ι i = (1/2 : ℝ) • ((fun _ => 1) - v) := by
    rw [Pi.basisFun_apply]
    funext j
    by_cases h : j = i
    · subst j
      norm_num [v]
    · simp [v, h]
  rw [he]
  exact smul_mem _ _ (sub_mem (sign_mem_span o hw) (sign_mem_span o hv))

def dual (u : ι → ℝ) : Form (ι → ℝ) := dotProductBilin ℝ ℝ u

omit [DecidableEq ι] in
@[simp] theorem dual_apply (u v : ι → ℝ) : dual u v = u ⬝ᵥ v := rfl

omit [DecidableEq ι] in
theorem dual_ne_zero {u : ι → ℝ} (hu : u ≠ 0) : dual u ≠ 0 := by
  classical
  intro hz
  apply hu
  funext i
  simpa [dotProduct_single] using DFunLike.congr_fun hz (Pi.single i (1 : ℝ))

theorem dual_surj (h : Form (ι → ℝ)) : ∃ u, dual u = h := by
  refine ⟨fun i => h (Pi.single i 1), ?_⟩
  let b := Pi.basisFun ℝ ι
  refine b.ext fun i => ?_
  simp [b, Pi.basisFun_apply, dotProduct_single]

variable [Nonempty M] {a : M → ι → ℝ}

theorem Isometric.covers (ha : Isometric a) (o : ι) :
    Covers (normals o) (fun z => dual (a z)) := by
  letI : Nonempty ι := ⟨o⟩
  intro S hs
  obtain ⟨_, h, hh⟩ := mem_chambers.mp hs
  obtain ⟨u, rfl⟩ := dual_surj h
  obtain ⟨z, hz, hsign⟩ := ha.support u
  exact ⟨z, dual_ne_zero hz, weak_prod hh (fun v hv => hsign v (mem_normals.mp hv).1)⟩

/-- The chamber-count lower bound directly from a linear isometric embedding. -/
theorem Isometric.chamber_bound (ha : Isometric a) (o : ι) (t : ℕ) :
    (chambers (normals o)).card ≤ Fintype.card M * 2 ^ (t + 2 * Fintype.card ι)
      + 4 * densePairs (normals o) t := by
  letI : Nonempty ι := ⟨o⟩
  have hn : 0 < finrank ℝ (ι → ℝ) := by rw [finrank_pi]; exact Fintype.card_pos
  simpa [finrank_pi] using (ha.covers o).count (normals_span o) hn t

end
end Cube
