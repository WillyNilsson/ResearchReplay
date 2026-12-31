module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Local signs and equal limiting masses

Finite algebra and the last limiting argument for the lemma labelled
`fairbits` of `selmer-number-fields/fields.tex`.
-/

public section

namespace Nilsson

open Filter Topology

section Local

variable {P I : Type*} [Fintype P] [Fintype I]
    {H : P → Type*} [∀ v, AddCommGroup (H v)]

/-- Independent joint restrictions of the characters and nondegeneracy of
each local cup pairing let a collection of local scalars realize any joint
change in the signs. No independence at a single place is required. -/
theorem local_sign_surjective {𝕜 : Type*} [Field 𝕜] [∀ v, Module 𝕜 (H v)]
    (B : ∀ v, H v →ₗ[𝕜] H v →ₗ[𝕜] 𝕜)
    (hB : ∀ v, Function.Injective (B v))
    (χ : I → ∀ v, H v) (hχ : LinearIndependent 𝕜 χ) :
    Function.Surjective (fun t : ∀ v, H v => fun i => ∑ v, B v (χ i v) (t v)) := by
  classical
  let L : (∀ v, H v) →ₗ[𝕜] ((∀ v, H v) → 𝕜) :=
    { toFun := fun x y => ∑ v, B v (x v) (y v)
      map_add' := by
        intro x x'
        funext y
        simp [Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        funext y
        simp [Finset.mul_sum] }
  have hi : Function.Injective L := by
    intro x x' h
    funext v
    apply hB v
    ext z
    have test (u : ∀ v, H v) : L u (Pi.single v z) = B v (u v) z := by
      change ∑ w, B w (u w) (Pi.single v z w) = _
      rw [Finset.sum_eq_single v]
      · simp
      · intro w _ hw
        rw [Pi.single_eq_of_ne hw, map_zero]
      · simp
    rw [← test, ← test, h]
  have span := span_flip_eq_top_iff_linearIndependent.mpr
    (hχ.map' L (LinearMap.ker_eq_bot.mpr hi))
  let T : (∀ v, H v) →ₗ[𝕜] I → 𝕜 :=
    { toFun := fun t i => ∑ v, B v (χ i v) (t v)
      map_add' := by
        intro t t'
        funext i
        simp [Finset.sum_add_distrib]
      map_smul' := by
        intro c t
        funext i
        simp [Finset.mul_sum] }
  change Function.Surjective T
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← span]
  exact Submodule.span_le.mpr fun _ ⟨t, ht⟩ => ⟨t, ht⟩

/-- Uniform local product of the oriented lifts. The local scalar actions
are allowed to have stabilizers. Weights may vary between orbits. -/
theorem weighted_fair_bits [∀ v, Module (ZMod 2) (H v)]
    {Y : P → Type*} [∀ v, Fintype (Y v)]
    (B : ∀ v, H v →ₗ[ZMod 2] H v →ₗ[ZMod 2] ZMod 2)
    (hB : ∀ v, Function.Injective (B v))
    (χ : I → ∀ v, H v) (hχ : LinearIndependent (ZMod 2) χ)
    (move : ∀ v, H v → Equiv.Perm (Y v)) (bit : ∀ v, Y v → I → ZMod 2)
    (change : ∀ v t y i, bit v (move v t y) i = bit v y i + B v (χ i v) t)
    (wt : (∀ v, Y v) → ℝ)
    (invariant : ∀ (t : ∀ v, H v) y, wt (fun v => move v (t v) (y v)) = wt y)
    (η : I → ZMod 2) [DecidableEq P] [DecidableEq I] :
    (∑ y : ∀ v, Y v, if (fun i => ∑ v, bit v (y v) i) = η then wt y else 0) =
      (∑ y, wt y) / 2 ^ Fintype.card I := by
  let score (y : ∀ v, Y v) (i : I) := ∑ v, bit v (y v) i
  let mass (a : I → ZMod 2) := ∑ y, if score y = a then wt y else 0
  have same (a : I → ZMod 2) : mass a = mass η := by
    obtain ⟨t, ht⟩ := local_sign_surjective B hB χ hχ (a - η)
    let e := Equiv.piCongrRight (fun v => move v (t v))
    have translate (y : ∀ v, Y v) : score (e y) = score y + (a - η) := by
      funext i
      change (∑ v, bit v (move v (t v) (y v)) i) = score y i + (a - η) i
      simp only [change, Finset.sum_add_distrib]
      exact congrArg (score y i + ·) (congrFun ht i)
    unfold mass
    rw [← e.sum_comp (fun y => if score y = a then wt y else 0)]
    apply Fintype.sum_congr
    intro y
    have he : score (e y) = a ↔ score y = η := by
      rw [translate, add_sub_left_comm, add_eq_left, sub_eq_zero]
    have hw : wt (e y) = wt y := invariant t y
    simp only [he, hw]
  have total : ∑ a, mass a = ∑ y, wt y := by
    unfold mass
    rw [Finset.sum_comm]
    simp
  change mass η = _
  rw [eq_div_iff (by positivity : (2 : ℝ) ^ Fintype.card I ≠ 0), ← total]
  simp_rw [same]
  simp [ZMod.card, mul_comm]

end Local

/-- If all disjoint pieces have the indicated lower bounds and their total
converges to the sum of those bounds, each lower bound is exact. -/
theorem partition_limit {A J : Type*} [Fintype J] {l : Filter A}
    (mass : A → J → ℝ) (bound : J → ℝ)
    (total : Tendsto (fun n => ∑ j, mass n j) l (𝓝 (∑ j, bound j)))
    (lower : ∀ j, ∀ a < bound j, ∀ᶠ n in l, a < mass n j)
    (j : J) : Tendsto (fun n => mass n j) l (𝓝 (bound j)) := by
  refine tendsto_order.mpr ⟨lower j, ?_⟩
  intro b hb
  let d := (b - bound j) / ((Fintype.card J : ℝ) + 1)
  have hd : 0 < d := div_pos (sub_pos.mpr hb) (by positivity)
  have hdb : ((Fintype.card J : ℝ) + 1) * d = b - bound j := by
    unfold d
    rw [mul_div_cancel₀ _ (by positivity)]
  have he : ∀ᶠ n in l, ∀ i, bound i - d < mass n i :=
    eventually_all.mpr (fun i => lower i _ (sub_lt_self _ hd))
  filter_upwards [he, total.eventually_lt_const (show ∑ i, bound i < (∑ i, bound i) + d
      from lt_add_of_pos_right _ hd)] with n hn ht
  have hs : mass n j - (bound j - d) ≤ ∑ i, (mass n i - (bound i - d)) :=
    Finset.single_le_sum (f := fun i => mass n i - (bound i - d))
      (fun i _ => sub_nonneg.mpr (hn i).le) (Finset.mem_univ _)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at hs
  linarith

/-- The limiting step of `fairbits`. The unseparated count and the compact
orbit lower bounds are inputs. It suffices to approximate the total from
below before inserting the fraction supplied by `weighted_fair_bits`. -/
theorem fair_bits_limit {A I : Type*} [Fintype I] [DecidableEq I] {l : Filter A}
    (mass : A → (I → ZMod 2) → ℝ) (T : ℝ)
    (total : Tendsto (fun n => ∑ η, mass n η) l (𝓝 T))
    (lower : ∀ a < T, ∀ η, ∀ᶠ n in l, a / 2 ^ Fintype.card I ≤ mass n η)
    (η : I → ZMod 2) :
    Tendsto (fun n => mass n η) l (𝓝 (T / 2 ^ Fintype.card I)) := by
  let c := (2 : ℝ) ^ Fintype.card I
  have hc : 0 < c := by unfold c; positivity
  apply partition_limit mass (fun _ => T / c) _ _ η
  · have hs : (∑ _ : I → ZMod 2, T / c) = T := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul]
      push_cast
      exact mul_div_cancel₀ _ hc.ne'
    rw [hs]
    exact total
  · intro j a ha
    obtain ⟨b, hb, hb'⟩ := exists_between ((lt_div_iff₀ hc).mp ha)
    exact (lower b hb' j).mono (fun _ h => lt_of_lt_of_le ((lt_div_iff₀ hc).mpr hb) h)

end Nilsson
