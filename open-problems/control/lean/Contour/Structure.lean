import Contour.Diagonal
import Contour.Triangular

/-!
# Algebraic properties of the diagonal construction
-/

noncomputable section
namespace Contour
open Classical

/-- Finite quotients of 2-power order separate elements. -/
def ResiduallyTwo (G : Type) [Group G] : Prop :=
  ∀ x : G, x ≠ 1 → ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (f : G →* Q),
    Function.Surjective f ∧ (∃ k : ℕ, Nat.card Q = 2^k) ∧ f x ≠ 1

/-- Every finite subset of the kernel generates a finite subgroup. -/
def LocallyFiniteKernel {G : Type} [Group G] (π : G →* Multiplicative ℤ) : Prop :=
  ∀ S : Finset G, (∀ x ∈ S, π x = 1) → Finite (Subgroup.closure (S : Set G))

variable {G : Type} [Group G] {T W : G}

theorem Height.onto (π : Height T W) : Function.Surjective π.hom := by
  intro z
  refine ⟨T ^ z.toAdd,Multiplicative.toAdd.injective ?_⟩
  rw [map_zpow,toAdd_zpow,π.shift,zsmul_eq_mul,mul_one, Int.cast_id]

theorem Height.local_finite (π : Height T W)
    (hgen : Subgroup.closure ({T,W} : Set G) = ⊤)
    (hf : ∀ R, Finite (window T W R)) : LocallyFiniteKernel π.hom := by
  intro S hs
  obtain ⟨R,hR⟩ := finite_bound hgen S.finite_toSet
  have hh : Subgroup.closure (S : Set G) ≤ window T W R := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    have hz : π.ht x = 0 := by unfold ht; rw [hs x hx]; rfl
    have hw := π.trim_mem (hR x hx)
    simpa [Height.trim,hz] using hw
  letI := hf R
  exact Finite.of_injective (fun y : Subgroup.closure (S : Set G) ↦
    (⟨y.val,hh y.property⟩ : window T W R))
    (fun _ _ he ↦ by have h := congrArg Subtype.val he; exact Subtype.ext h)

private theorem separates {H : Type} [Group H] [Finite H]
    {x : G} (f : G →* H) (h : IsPGroup 2 f.range) (hx : f x ≠ 1) :
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (f : G →* Q),
      Function.Surjective f ∧ (∃ k : ℕ, Nat.card Q = 2^k) ∧ f x ≠ 1 := by
  refine ⟨f.range, inferInstance,inferInstance,f.rangeRestrict,f.rangeRestrict_surjective,
    IsPGroup.iff_card.mp h, fun he ↦ hx ?_⟩
  exact congrArg Subtype.val he

namespace Diagonal
variable (Y : Set ℕ) (M : ℕ → ℕ)

theorem projection_two (j : ℕ) : IsPGroup 2 (proj Y M j).range := by
  have hn : 4*width j = 2^(2+(j+1)) := by rw [pow_add]; rfl
  apply Device.level_two hn (generated Y M)
  · by_cases hj : j ∈ Y
    · exact Or.inl (proj_a Y M hj)
    exact Or.inr (proj_a_off Y M hj)
  by_cases hj : j ∈ Y
  · exact Or.inl (proj_b Y M hj)
  exact Or.inr (proj_b_off Y M hj)

theorem residual : ResiduallyTwo (Carrier Y M) := by
  intro x hx
  by_cases hs : ∃ j, proj Y M j x ≠ 1
  · obtain ⟨j,hj⟩ := hs
    exact separates _ (projection_two Y M j) hj
  push Not at hs
  let z := (height Y M).ht x
  have hz : z ≠ 0 := by
    intro he
    apply hx
    apply Subtype.ext
    apply Prod.ext
    · exact Multiplicative.toAdd.injective he
    exact funext hs
  let k := z.natAbs
  let Q := Multiplicative (ZMod (2^k))
  let f : Carrier Y M →* Q :=
    ((Int.castAddHom (ZMod (2^k))).toMultiplicative).comp (height Y M).hom
  have hcard : Nat.card Q = 2^k := Nat.card_zmod _
  apply separates f ((IsPGroup.of_card hcard).to_subgroup f.range)
  intro he
  have hc : (z : ZMod (2^k)) = 0 := congrArg Multiplicative.toAdd he
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd z _).mp hc
  exact hz (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
    simp only [Int.natAbs_natCast]
    exact Nat.lt_two_pow_self))

end Diagonal
end Contour
