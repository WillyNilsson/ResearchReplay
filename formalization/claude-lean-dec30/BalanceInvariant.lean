import PairDefect
import PairSeparation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# BalanceInvariant

`A, E ⊆ End_K(U)` are subspaces, with `U` finite-dimensional. We assume `1 ∈ A`,
`E ≤ A`, `A * A ⊆ A`, `A * E ⊆ E` and `E * A ⊆ E`. For example, take
`A = K1 + E` when `E` is closed under products.

We prove two results.

* The defect `max_C (dim C - dim E C)` equals the stable-pair maximum
  `max_{(D,V) stable} (dim V - dim D)`. This is stated with a threshold `r`.
* Zero defect is equivalent to `1 ∈ E`. This uses `PairSeparation` and
  `PairDefect.main`.
-/

namespace BalanceInvariant

open Module

variable {K U : Type*} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]

/-- `App B C` is the span of all images `b v` with `b ∈ B` and `v ∈ C`. -/
abbrev App (B : Submodule K (Module.End K U)) (C : Submodule K U) : Submodule K U :=
  PairDefect.EC B C

/-- A pair `(D, V)` is stable when `D ≤ V`, `A D ≤ D`, `A V ≤ V` and `E V ≤ D`. -/
def Stable (A E : Submodule K (Module.End K U)) (D V : Submodule K U) : Prop :=
  D ≤ V ∧ App A D ≤ D ∧ App A V ≤ V ∧ App E V ≤ D

lemma app_comp_le (B F G : Submodule K (Module.End K U))
    (h : ∀ a ∈ B, ∀ b ∈ F, a * b ∈ G) (C : Submodule K U) :
    App B (App F C) ≤ App G C := by
  show Submodule.span K {w | ∃ a ∈ B, ∃ v ∈ App F C, w = a v} ≤ App G C
  rw [Submodule.span_le]
  rintro x ⟨a, ha, w, hw, rfl⟩
  have key : App F C ≤ (App G C).comap a := by
    show Submodule.span K {w | ∃ b ∈ F, ∃ v ∈ C, w = b v} ≤ _
    rw [Submodule.span_le]
    rintro y ⟨b, hb, v, hv, rfl⟩
    show a (b v) ∈ App G C
    have := PairDefect.apply_mem_EC G C (h a ha b hb) hv
    exact this
  exact key hw

lemma app_mono_left {E A : Submodule K (Module.End K U)} (hEA : E ≤ A)
    (C : Submodule K U) : App E C ≤ App A C := by
  show Submodule.span K {w | ∃ e ∈ E, ∃ v ∈ C, w = e v} ≤
    Submodule.span K {w | ∃ a ∈ A, ∃ v ∈ C, w = a v}
  exact Submodule.span_mono (by
    rintro w ⟨e, he, v, hv, rfl⟩
    exact ⟨e, hEA he, v, hv, rfl⟩)

lemma le_app (A : Submodule K (Module.End K U)) (h1 : (1 : Module.End K U) ∈ A)
    (C : Submodule K U) : C ≤ App A C := by
  intro v hv
  have := PairDefect.apply_mem_EC A C h1 hv
  exact this

-- Scope: for every r, some C has r + dim (E C) ≤ dim C iff some stable pair
-- (D, V) has r + dim D ≤ dim V. Hypotheses: 1 ∈ A, E ≤ A, AA ⊆ A, AE ⊆ E, EA ⊆ E.
theorem defect_iff_stable (A E : Submodule K (Module.End K U))
    (h1 : (1 : Module.End K U) ∈ A) (hEA : E ≤ A)
    (hAA : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A)
    (hAE : ∀ a ∈ A, ∀ e ∈ E, a * e ∈ E)
    (hEA' : ∀ e ∈ E, ∀ a ∈ A, e * a ∈ E) (r : ℕ) :
    (∃ C : Submodule K U, r + finrank K (App E C) ≤ finrank K C) ↔
      ∃ D V : Submodule K U, Stable A E D V ∧ r + finrank K D ≤ finrank K V := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨App E C, App A C, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · exact app_mono_left hEA C
    · exact app_comp_le A E E hAE C
    · exact app_comp_le A A A hAA C
    · exact app_comp_le E A E hEA' C
    · have := Submodule.finrank_mono (le_app A h1 C)
      omega
  · rintro ⟨D, V, ⟨_, _, _, hVD⟩, hr⟩
    refine ⟨V, ?_⟩
    have := Submodule.finrank_mono hVD
    omega

-- Scope: for E closed under products, 1 ∈ E iff every C has dim C ≤ dim (E C),
-- i.e. the defect is zero.
theorem one_mem_iff_zero_defect (E : Submodule K (Module.End K U))
    (hm : ∀ A ∈ E, ∀ B ∈ E, A * B ∈ E) :
    (1 : Module.End K U) ∈ E ↔ ∀ C : Submodule K U, finrank K C ≤ finrank K (App E C) := by
  constructor
  · intro h1 C
    exact Submodule.finrank_mono (le_app E h1 C)
  · intro h
    by_contra h1
    obtain ⟨v, φ, hφ1, hφ0⟩ := PairSeparation.exists_normalized_witness E hm h1
    have hv0 : v ≠ 0 := by
      rintro rfl
      rw [map_zero] at hφ1
      exact zero_ne_one hφ1
    set H : Submodule K U := Submodule.span K {v} with hH
    have hrank : 1 ≤ finrank K H := by
      rw [hH, finrank_span_singleton hv0]
    have hle : PairDefect.EC E H ≤ LinearMap.ker φ := by
      show Submodule.span K {w | ∃ A ∈ E, ∃ u ∈ H, w = A u} ≤ _
      rw [Submodule.span_le]
      rintro y ⟨A, hA, w, hw, rfl⟩
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_smul, map_smul, hφ0 A hA, smul_zero]
    have hdis : Disjoint H (PairDefect.EC E H) := by
      rw [Submodule.disjoint_def]
      intro x hx hxE
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      have := hle hxE
      rw [LinearMap.mem_ker, map_smul, hφ1, smul_eq_mul, mul_one] at this
      rw [this, zero_smul]
    obtain ⟨C, hC⟩ := (PairDefect.main E hm 1).mpr ⟨H, hrank, hdis⟩
    have h2 : finrank K C ≤ finrank K (PairDefect.EC E C) := h C
    omega

-- Scope: under the hypotheses of `defect_iff_stable`, 1 ∈ E iff there is no
-- stable pair (D, V) with dim D < dim V.
theorem one_mem_iff_no_stable_gap (A E : Submodule K (Module.End K U))
    (h1 : (1 : Module.End K U) ∈ A) (hEA : E ≤ A)
    (hAA : ∀ a ∈ A, ∀ b ∈ A, a * b ∈ A)
    (hAE : ∀ a ∈ A, ∀ e ∈ E, a * e ∈ E)
    (hEA' : ∀ e ∈ E, ∀ a ∈ A, e * a ∈ E) :
    (1 : Module.End K U) ∈ E ↔
      ¬ ∃ D V : Submodule K U, Stable A E D V ∧ 1 + finrank K D ≤ finrank K V := by
  have hm : ∀ a ∈ E, ∀ b ∈ E, a * b ∈ E := fun a ha b hb => hEA' a ha b (hEA hb)
  rw [← defect_iff_stable A E h1 hEA hAA hAE hEA' 1, one_mem_iff_zero_defect E hm]
  constructor
  · rintro h ⟨C, hC⟩
    have := h C
    omega
  · intro h C
    by_contra hc
    exact h ⟨C, by omega⟩

end BalanceInvariant

#print axioms BalanceInvariant.defect_iff_stable
#print axioms BalanceInvariant.one_mem_iff_zero_defect
#print axioms BalanceInvariant.one_mem_iff_no_stable_gap
