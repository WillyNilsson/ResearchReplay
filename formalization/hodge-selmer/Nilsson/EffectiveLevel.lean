module

public import Nilsson.EffectiveSigns
public import Nilsson.EffectiveLength

/-!
# Both extremal lines and the exact level of a simple constituent

The projectors separate the Hodge circle exponents. Evaluation
generates the target by homogeneous images. Conversely each conjugate
exponent occurs on a nonzero restriction to a minimal derived type.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Effective

open Finset
open scoped Classical

variable {I H K U : Type*} [Fintype I] [AddGroup H] [Fintype H] [Field K]
    [AddCommGroup U] [Module K U]

/-- Translation of the spectrum in Lemma minimal. -/
theorem translated (d t b : ℝ) (low : -b ≤ -d+t) (high : d+t ≤ b) :
    d ≤ b ∧ (b = d → t = 0) := by
  constructor
  · linarith
  · intro h; linarith

/-- An irreducible restriction of a homogeneous map, with both extremes
in its source. Its image is graded by the indicated shifted weights. -/
structure Extremes (π : ℝ → U →ₗ[K] U) (d e : ℝ) where
  E : Type
  [group : AddCommGroup E]
  [mod : Module K E]
  places : ℝ → Submodule K E
  plus : ∃ v ∈ places d, v ≠ 0
  minus : ∃ v ∈ places (-d), v ≠ 0
  f : E →ₗ[K] U
  inj : Function.Injective f
  homogeneous : ∀ t v, v ∈ places t → π (t+e) (f v) = f v

def spectrum (π : ℝ → U →ₗ[K] U) : Set ℝ :=
  {z | ∃ t v, v ≠ 0 ∧ π t v = v ∧ |t| = z}

theorem Extremes.extreme {π : ℝ → U →ₗ[K] U} {d e : ℝ} (D : Extremes π d e)
    (hd : 0 ≤ d) : d+|e| ∈ spectrum π := by
  let := D.group
  let := D.mod
  by_cases h : 0 ≤ e
  · obtain ⟨v,hv,hn⟩ := D.plus
    exact ⟨_,D.f v,fun h => hn (D.inj (h.trans (map_zero D.f).symm)),
      D.homogeneous _ _ hv,by rw [abs_of_nonneg (add_nonneg hd h),abs_of_nonneg h]⟩
  obtain ⟨v,hv,hn⟩ := D.minus
  exact ⟨_,D.f v,fun h => hn (D.inj (h.trans (map_zero D.f).symm)),
    D.homogeneous _ _ hv,by rw [abs_of_nonpos (by linarith : -d+e ≤ 0),
      abs_of_nonpos (by linarith : e ≤ 0)]; ring⟩

namespace Signs

variable (S : Signs I H) (m : I → ℤ) (d : ℕ) (π : ℝ → U →ₗ[K] U)

def exponentZ (g : H) := S.exponent (fun i => (m i : ℝ)) g

/-- Homogeneous evaluation vectors. Each exponent has a tensor part
of absolute value at most d and a CM character contribution. -/
def images : Set U :=
  {v | ∃ (g : H) (s : ℝ), |s| ≤ d ∧
    ∀ t, t ≠ s + S.exponentZ m g → π t v = 0}

theorem exact_level (eval : Submodule.span K (S.images m d π) = ⊤)
    (maps : ∀ g, Nonempty (Extremes π d (S.exponentZ m g))) :
    IsGreatest (spectrum π) (d + S.level (fun i => (m i:ℝ))) := by
  constructor
  · obtain ⟨g,he⟩ := S.attained (fun i => (m i:ℝ))
    obtain ⟨D⟩ := maps g
    rw [he]
    exact D.extreme (Nat.cast_nonneg d)
  rintro _ ⟨t,v,hv,ht,rfl⟩
  by_contra! h
  have vanish (u : U) (hu : u ∈ Submodule.span K (S.images m d π)) : π t u = 0 := by
    induction hu using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g,s,hs,hg⟩ := hy
      apply hg
      intro he
      rw [he] at h
      exact h.not_ge ((abs_add_le ..).trans (add_le_add hs (S.le_level _ g)))
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add,hx,hy,zero_add]
    | smul k x _ hx => rw [map_smul,hx,smul_zero]
  exact hv (ht.symm.trans (vanish v (by rw [eval]; trivial)))

theorem fourier_bound [Nonempty I] (eval : Submodule.span K (S.images m d π) = ⊤)
    (maps : ∀ g, Nonempty (Extremes π d (S.exponentZ m g))) :
    length (elliptic I) m = ∑ i, (m i).natAbs ∧
    IsGreatest (spectrum π) (d + S.level (fun i => (m i:ℝ))) ∧
    d + (length (elliptic I) m:ℝ) / Real.sqrt (Fintype.card I) ≤
      d + S.level (fun i => (m i:ℝ)) := by
  refine ⟨elliptic_length m, S.exact_level m d π eval maps, add_le_add_right ?_ _⟩
  rw [elliptic_length,mass]
  simpa using S.lower (fun i => (m i:ℝ))

end Signs
end Nilsson.Effective

#print axioms Nilsson.Effective.translated
#print axioms Nilsson.Effective.Signs.exact_level
#print axioms Nilsson.Effective.Signs.fourier_bound
