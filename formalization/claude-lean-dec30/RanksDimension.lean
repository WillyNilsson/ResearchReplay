import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# RanksDimension

An abstract version of the "lower block" step from the manuscript.
`S` is a bracket-closed linear subspace of `End V` (a Lie algebra of
endomorphisms). Fix `e ≠ 0` and a covector `f` with `f e = 1`, so that
`V = span e ⊕ ker f`.

Hypothesis: for every `T ∈ S`, the rank-one map
`v ↦ f v • (T e - f (T e) • e)` lies in `S`.

We show the following.
* The reachable subspace `span e + {T e | T ∈ S}` is `S`-stable.
  The proof uses commutators only.
* If `V` is irreducible under `S`, this subspace is all of `V`.
  Consequently every lower block `v ↦ f v • w` with `f w = 0` lies in `S`.

No finite-dimensionality or classification is needed.
-/

namespace RanksDimension

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The reachable subspace `span(e) + image(S → V, T ↦ T e)`,
given by its explicit element description. -/
def reach (S : Submodule K (Module.End K V)) (e : V) : Submodule K V where
  carrier := {v | ∃ c : K, ∃ T ∈ S, v = c • e + T e}
  add_mem' := by
    rintro a b ⟨c, T, hT, rfl⟩ ⟨d, U, hU, rfl⟩
    exact ⟨c + d, T + U, S.add_mem hT hU, by rw [LinearMap.add_apply, add_smul]; abel⟩
  zero_mem' := ⟨0, 0, S.zero_mem, by simp⟩
  smul_mem' := by
    rintro r a ⟨c, T, hT, rfl⟩
    exact ⟨r * c, r • T, S.smul_mem r hT, by rw [LinearMap.smul_apply, smul_add, mul_smul]⟩

theorem mem_reach (S : Submodule K (Module.End K V)) (e v : V) :
    v ∈ reach S e ↔ ∃ c : K, ∃ T ∈ S, v = c • e + T e := Iff.rfl

/-- Scope: the reachable subspace `span e + S·e` is stable under every `A ∈ S`.
Assumptions: `S` is bracket-closed, `f e = 1`, and the rank-one maps
`f ⊗ (T e - f(T e) e)` lie in `S`. -/
theorem reach_stable (S : Submodule K (Module.End K V)) (e : V) (f : Module.Dual K V)
    (hfe : f e = 1)
    (hbr : ∀ A ∈ S, ∀ B ∈ S, A * B - B * A ∈ S)
    (hrank : ∀ T ∈ S, f.smulRight (T e - f (T e) • e) ∈ S) :
    ∀ A ∈ S, ∀ v ∈ reach S e, A v ∈ reach S e := by
  have hmul : ∀ X Y : Module.End K V, ∀ v, (X * Y) v = X (Y v) := fun _ _ _ => rfl
  have hsr : ∀ w v : V, f.smulRight w v = f v • w := fun _ _ => rfl
  intro A hA v hv
  rw [mem_reach] at hv
  obtain ⟨c, T, hT, rfl⟩ := hv
  have hR := hrank A hA
  rw [mem_reach]
  refine ⟨-(f (T e) * f (A e)),
    c • A + (A * T - T * A) + f (A e) • T
      + (T * f.smulRight (A e - f (A e) • e) - f.smulRight (A e - f (A e) • e) * T)
      + f (T e) • A, ?_, ?_⟩
  · exact S.add_mem (S.add_mem (S.add_mem (S.add_mem (S.smul_mem c hA) (hbr A hA T hT))
      (S.smul_mem _ hT)) (hbr T hT _ hR)) (S.smul_mem _ hA)
  · simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, hmul, hsr,
      map_add, map_sub, map_smul, hfe, one_smul, smul_sub, smul_add, mul_smul, neg_smul]
    abel

/-- Scope (principal result): suppose `V` is irreducible under `S`, meaning the only
`S`-stable subspaces are `⊥` and `⊤`. Then the reachable subspace is all of `V`.
Moreover every lower block `v ↦ f v • w` with `w ∈ ker f` lies in `S`. -/
theorem lower_blocks_mem (S : Submodule K (Module.End K V)) (e : V) (f : Module.Dual K V)
    (he : e ≠ 0) (hfe : f e = 1)
    (hbr : ∀ A ∈ S, ∀ B ∈ S, A * B - B * A ∈ S)
    (hrank : ∀ T ∈ S, f.smulRight (T e - f (T e) • e) ∈ S)
    (hirr : ∀ W : Submodule K V, (∀ A ∈ S, ∀ v ∈ W, A v ∈ W) → W = ⊥ ∨ W = ⊤) :
    reach S e = ⊤ ∧ ∀ w : V, f w = 0 → f.smulRight w ∈ S := by
  have htop : reach S e = ⊤ := by
    rcases hirr _ (reach_stable S e f hfe hbr hrank) with h | h
    · exfalso
      have hmem : e ∈ reach S e := ⟨1, 0, S.zero_mem, by simp⟩
      rw [h] at hmem
      exact he ((Submodule.mem_bot K).1 hmem)
    · exact h
  refine ⟨htop, ?_⟩
  intro w hw
  have hwm : w ∈ reach S e := by rw [htop]; exact Submodule.mem_top
  rw [mem_reach] at hwm
  obtain ⟨c, T, hT, hwT⟩ := hwm
  have hc : c = -f (T e) := by
    have h1 := congrArg f hwT
    rw [map_add, map_smul, hfe, smul_eq_mul, mul_one, hw] at h1
    linear_combination -h1
  have hw' : w = T e - f (T e) • e := by
    rw [hwT, hc, neg_smul]
    abel
  rw [hw']
  exact hrank T hT

end RanksDimension

#print axioms RanksDimension.reach_stable
#print axioms RanksDimension.lower_blocks_mem
