module

public import Nilsson.TracePowers

/-! The numerical perturbation argument of ranks.tex, Lemma forward.
The split map is allowed to be between different graded pieces. -/
@[expose] public section
noncomputable section
namespace Nilsson.CycleRank
open Module LinearMap

variable {k V W E : Type*} [Field k] [CharZero k]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [AddCommGroup E] [Module k E]

theorem bijective_of_traces (f : V →ₗ[k] W) (g : V ≃ₗ[k] W)
    (ht : ∀ i : ℕ, trace k V ((g.symm.toLinearMap.comp (f-g.toLinearMap))^(i+1)) = 0) :
    Function.Bijective f := by
  have hu := (TracePowers.nilpotent _ ht).isUnit_one_add
  have he : (1 : End k V) + g.symm.toLinearMap.comp (f-g.toLinearMap) =
      g.symm.toLinearMap.comp f := by
    ext x
    simp [map_sub]
  rw [he,isUnit_iff_ker_eq_bot] at hu
  have h := ker_eq_bot.mp hu
  let : FiniteDimensional k W := Module.Finite.of_surjective g.toLinearMap g.surjective
  have hi : Function.Injective f := fun _ _ e => h (congrArg g.symm e)
  exact ⟨hi,(injective_iff_surjective_of_finrank_eq_finrank g.finrank_eq).mp hi⟩

/-- Algebraic operators and a two-sided additive ideal of numerical errors.
All coefficient extensions are absorbed into the chosen subring. -/
structure Operators (k E : Type*) [Field k] [AddCommGroup E] [Module k E] where
  alg : Subring (End k E)
  num : AddSubgroup (End k E)
  sub : ∀ {x}, x ∈ num → x ∈ alg
  left : ∀ {x y}, x ∈ alg → y ∈ num → x * y ∈ num
  right : ∀ {x y}, x ∈ num → y ∈ alg → x * y ∈ num

variable (A : Operators k E)
omit [CharZero k] in
theorem Operators.powers {u v : End k E} (hu : u ∈ A.alg) (hv : v ∈ A.alg)
    (h : u - v ∈ A.num) (d : ℕ) : u^d - v^d ∈ A.num := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,← sub_add_sub_cancel _ (u^n*v) _,← mul_sub,← sub_mul]
    exact A.num.add_mem (A.left (A.alg.pow_mem hu _) h) (A.right ih hv)

omit [CharZero k] [FiniteDimensional k V] in
theorem Operators.block_powers {b : V →ₗ[k] E} {a : E →ₗ[k] V} {z : End k E}
    (h : b.comp a ∈ A.alg) (hz : z ∈ A.num) (n : ℕ) :
    ∃ t ∈ A.num, (a.comp (z.comp b))^(n+1) = a.comp (t.comp b) := by
  induction n with
  | zero => exact ⟨z,hz,pow_one _⟩
  | succ n ih =>
    obtain ⟨t,ht,he⟩ := ih
    refine ⟨t * b.comp a * z,A.right (A.right ht h) (A.sub hz),?_⟩
    rw [pow_succ,he]
    rfl

/-- Here u is the operator on the bundle, v the split operator,
b the inclusion of the source grade and c the projection onto the target
grade. The inverse of the split power is the correspondence in haux.
Only the trace on this grade is required. -/
theorem forward {u v : End k E} (d : ℕ)
    (hu : u ∈ A.alg) (hv : v ∈ A.alg) (h : u-v ∈ A.num)
    (b : V →ₗ[k] E) (c : E →ₗ[k] W) (g : V ≃ₗ[k] W)
    (hg : g.toLinearMap = c.comp ((v^d).comp b))
    (haux : b.comp (g.symm.toLinearMap.comp c) ∈ A.alg)
    (ht : ∀ z ∈ A.num, trace k V ((g.symm.toLinearMap.comp c).comp (z.comp b)) = 0) :
    Function.Bijective (c.comp ((u^d).comp b)) := by
  apply bijective_of_traces _ g
  intro i
  obtain ⟨t,ht',he⟩ := A.block_powers haux (A.powers hu hv h d) i
  rw [hg,← comp_sub,← sub_comp,← comp_assoc,he]
  exact ht _ ht'

end Nilsson.CycleRank
