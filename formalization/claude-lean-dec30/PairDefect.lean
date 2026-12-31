import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace PairDefect

open Module

variable {K U : Type*} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]

/-- `EC E C` is the span of all images `A v` with `A ∈ E`, `v ∈ C`. -/
def EC (E : Submodule K (Module.End K U)) (C : Submodule K U) : Submodule K U :=
  Submodule.span K {w | ∃ A ∈ E, ∃ v ∈ C, w = A v}

lemma EC_mono (E : Submodule K (Module.End K U)) {C D : Submodule K U} (h : C ≤ D) :
    EC E C ≤ EC E D :=
  Submodule.span_mono (by
    rintro w ⟨A, hA, v, hv, rfl⟩
    exact ⟨A, hA, v, h hv, rfl⟩)

lemma apply_mem_EC (E : Submodule K (Module.End K U)) (C : Submodule K U)
    {A : Module.End K U} (hA : A ∈ E) {v : U} (hv : v ∈ C) : A v ∈ EC E C :=
  Submodule.subset_span ⟨A, hA, v, hv, rfl⟩

/-- Closure under products: every `A ∈ E` maps `EC E C` into itself. -/
lemma EC_stable (E : Submodule K (Module.End K U))
    (hE : ∀ A ∈ E, ∀ B ∈ E, A * B ∈ E) (C : Submodule K U)
    {A : Module.End K U} (hA : A ∈ E) {w : U} (hw : w ∈ EC E C) : A w ∈ EC E C := by
  have key : EC E C ≤ (EC E C).comap A := by
    show Submodule.span K {w | ∃ A ∈ E, ∃ v ∈ C, w = A v} ≤ _
    rw [Submodule.span_le]
    rintro x ⟨B, hB, v, hv, rfl⟩
    show A (B v) ∈ Submodule.span K {w | ∃ A ∈ E, ∃ v ∈ C, w = A v}
    exact Submodule.subset_span ⟨A * B, hE A hA B hB, v, hv, rfl⟩
  exact key hw

/-- `E (H + E H) ≤ E H`. -/
lemma EC_sup_le (E : Submodule K (Module.End K U))
    (hE : ∀ A ∈ E, ∀ B ∈ E, A * B ∈ E) (H : Submodule K U) :
    EC E (H ⊔ EC E H) ≤ EC E H := by
  show Submodule.span K {w | ∃ A ∈ E, ∃ v ∈ H ⊔ EC E H, w = A v} ≤ _
  rw [Submodule.span_le]
  rintro x ⟨A, hA, v, hv, rfl⟩
  obtain ⟨h, hh, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
  show A (h + w) ∈ EC E H
  rw [map_add]
  exact add_mem (apply_mem_EC E H hA hh) (EC_stable E hE H hA hw)

/-- Formula (3) with threshold `r`: for a multiplicatively closed subspace `E` of
endomorphisms of a finite-dimensional space `U`, some subspace `C` has
`dim C - dim EC ≥ r` iff some subspace `H` with `H ∩ EH = 0` has `dim H ≥ r`. -/
theorem main (E : Submodule K (Module.End K U))
    (hE : ∀ A ∈ E, ∀ B ∈ E, A * B ∈ E) (r : ℕ) :
    (∃ C : Submodule K U, r + finrank K (EC E C) ≤ finrank K C) ↔
      ∃ H : Submodule K U, r ≤ finrank K H ∧ Disjoint H (EC E H) := by
  constructor
  · rintro ⟨C, hC⟩
    set D := C ⊓ EC E C with hD
    obtain ⟨H', hH'⟩ := Submodule.exists_isCompl D
    refine ⟨H' ⊓ C, ?_, ?_⟩
    · have hle : C ≤ D ⊔ (H' ⊓ C) := by
        intro x hx
        have hx' : x ∈ D ⊔ H' := by
          rw [hH'.sup_eq_top]; exact Submodule.mem_top
        obtain ⟨d, hd, h, hh, rfl⟩ := Submodule.mem_sup.mp hx'
        have hdC : d ∈ C := (Submodule.mem_inf.mp hd).1
        have hhC : h ∈ C := by
          have := sub_mem hx hdC
          simpa using this
        exact Submodule.mem_sup.mpr ⟨d, hd, h, Submodule.mem_inf.mpr ⟨hh, hhC⟩, rfl⟩
      have h1 : finrank K C ≤ finrank K ↥(D ⊔ (H' ⊓ C)) := Submodule.finrank_mono hle
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq D (H' ⊓ C)
      have h3 : finrank K D ≤ finrank K (EC E C) := Submodule.finrank_mono inf_le_right
      omega
    · rw [Submodule.disjoint_def]
      intro x hx hx2
      have hxC : x ∈ C := (Submodule.mem_inf.mp hx).2
      have hxE : x ∈ EC E C := EC_mono E inf_le_right hx2
      have hxD : x ∈ D := Submodule.mem_inf.mpr ⟨hxC, hxE⟩
      exact (Submodule.disjoint_def.mp hH'.disjoint) x hxD (Submodule.mem_inf.mp hx).1
  · rintro ⟨H, hr, hdis⟩
    refine ⟨H ⊔ EC E H, ?_⟩
    have h1 : finrank K (EC E (H ⊔ EC E H)) ≤ finrank K (EC E H) :=
      Submodule.finrank_mono (EC_sup_le E hE H)
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq H (EC E H)
    rw [disjoint_iff.mp hdis] at h2
    simp only [finrank_bot, add_zero] at h2
    omega

end PairDefect

#print axioms PairDefect.main
