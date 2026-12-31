module

public import Nilsson.Exact
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rank factorizations over a field

For fixed E, compose a surjection V → E with an injection E → W.
For every map f of the resulting rank the fiber is the set of
linear isomorphisms E ≃ range f. In particular its cardinality is
that of the full linear group of E.
-/

@[expose] public section
noncomputable section

namespace Nilsson.AllRanks
open LinearMap Module

variable (k V W : Type*) [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

abbrev Injections := {f : V →ₗ[k] W // Function.Injective f}
abbrev Surjections := {f : V →ₗ[k] W // Function.Surjective f}
abbrev Stratum (r : ℕ) := {f : V →ₗ[k] W // finrank k (range f) = r}

variable {k V W} {E : Type*} [AddCommGroup E] [Module k E]

def compose (p : Surjections k V E × Injections k E W) :
    Stratum k V W (finrank k E) :=
  ⟨p.2.val.comp p.1.val, by
    rw [range_comp_of_range_eq_top _ (range_eq_top.mpr p.1.property),
      finrank_range_of_inj p.2.property]⟩

def factors (f : Stratum k V W (finrank k E)) (e : E ≃ₗ[k] range f.val) :
    {p : Surjections k V E × Injections k E W // compose p = f} :=
  ⟨⟨⟨e.symm.toLinearMap.comp f.val.rangeRestrict, e.symm.surjective.comp
        f.val.surjective_rangeRestrict⟩,
      ⟨(range f.val).subtype.comp e.toLinearMap,Subtype.val_injective.comp e.injective⟩⟩,
    Subtype.ext (by
      ext x
      change ((e (e.symm (f.val.rangeRestrict x))) : W) = f.val x
      rw [e.apply_symm_apply]
      rfl)⟩

/-- The factorization can be recovered uniquely from the identification
of the intermediate space with the image. -/
theorem factors_bijective (f : Stratum k V W (finrank k E)) :
    Function.Bijective (factors f) := by
  constructor
  · intro e e' he
    ext x
    exact congrArg (fun p => p.val.2.val x) he
  rintro ⟨⟨s,i⟩,h⟩
  have he : i.val.comp s.val = f.val := congrArg Subtype.val h
  have hi : range i.val = range f.val := by
    rw [← he,range_comp_of_range_eq_top _ (range_eq_top.mpr s.property)]
  let e := (LinearEquiv.ofInjective i.val i.property).trans (LinearEquiv.ofEq _ _ hi)
  have he' (x : E) : (e x : W) = i.val x := rfl
  refine ⟨e, Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
  · apply LinearMap.ext
    intro x
    change e.symm (f.val.rangeRestrict x) = s.val x
    apply e.injective
    rw [e.apply_symm_apply]
    apply Subtype.ext
    rw [he']
    exact (DFunLike.congr_fun he x).symm
  · exact LinearMap.ext he'

def factorEquiv (f : Stratum k V W (finrank k E)) :
    (E ≃ₗ[k] range f.val) ≃ {p : Surjections k V E × Injections k E W // compose p = f} :=
  Equiv.ofBijective _ (factors_bijective f)

def isoInjections [FiniteDimensional k E] [FiniteDimensional k W]
    (h : finrank k E = finrank k W) :
    (E ≃ₗ[k] W) ≃ Injections k E W where
  toFun e := ⟨e.toLinearMap,e.injective⟩
  invFun i := LinearEquiv.ofBijective i.val
    ⟨i.property,(injective_iff_surjective_of_finrank_eq_finrank h).mp i.property⟩
  left_inv _ := by ext; rfl
  right_inv _ := rfl

variable (k V W)

/-- Number of ordered independent r-tuples in dimension n over a field of
size q. This automatically vanishes when r > n. -/
def ways (q n r : ℕ) := ∏ i : Fin r, (q^n - q^i.val)

theorem ways_zero {n r : ℕ} (h : n < r) (q : ℕ) : ways q n r = 0 := by
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨n,h⟩ : Fin r)) (Nat.sub_self _)

variable [Finite k] [Finite V] [Finite W]

theorem injections_count :
    Nat.card (Injections k V W) = ways (Nat.card k) (finrank k W) (finrank k V) := by
  by_cases h : finrank k V ≤ finrank k W
  · have H := uniform_rank_exact k V W
    rw [min_eq_left h,max_eq_right h] at H
    refine Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight ?_)) H
    intro f
    refine ⟨fun hf => finrank_range_of_inj hf, fun hf => ?_⟩
    rw [← ker_eq_bot,← Submodule.finrank_eq_zero]
    have := f.finrank_range_add_finrank_ker
    omega
  · let : IsEmpty (Injections k V W) := ⟨fun f =>
      h (finrank_le_finrank_of_injective f.property)⟩
    rw [ways_zero (lt_of_not_ge h),Nat.card_of_isEmpty]

theorem surjections_count :
    Nat.card (Surjections k V W) = ways (Nat.card k) (finrank k V) (finrank k W) := by
  by_cases h : finrank k W ≤ finrank k V
  · have H := uniform_rank_exact k V W
    rw [min_eq_right h,max_eq_left h] at H
    refine Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight ?_)) H
    intro f
    rw [← range_eq_top]
    exact ⟨fun he => by rw [he,finrank_top], Submodule.eq_top_of_finrank_eq⟩
  · let : IsEmpty (Surjections k V W) := ⟨fun f =>
      h (finrank_le_finrank_of_surjective f.property)⟩
    rw [ways_zero (lt_of_not_ge h),Nat.card_of_isEmpty]

end Nilsson.AllRanks
end
