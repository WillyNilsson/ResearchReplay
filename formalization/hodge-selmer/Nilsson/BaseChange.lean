module

public import Nilsson.BaseChars
public import Nilsson.FairBits
import Mathlib.Tactic.Ring

/-!
# Conditional base-change averages

The final limit calculation in Theorem `basechange` of
`selmer-number-fields/fields.tex`, with the arithmetic inputs made explicit.
-/

public section

namespace Nilsson

open Filter Topology Module
open scoped Classical

noncomputable section

/-- Finite data for one nonexceptional curve. `S` models the sum-condition
group over the ground field. The independent duality input is its dimension.
`W` is the intersection, `V` the base-changed space. -/
structure QuadraticData where
  S : Type*
  W : Type*
  V : Type*
  [addS : AddCommGroup S]
  [modS : Module (ZMod 2) S]
  [finS : Finite S]
  [addW : AddCommGroup W]
  [modW : Module (ZMod 2) W]
  [finW : Fintype W]
  [addV : AddCommGroup V]
  [modV : Module (ZMod 2) V]
  [finV : Finite V]
  b : ℕ
  σ : V →ₗ[ZMod 2] V
  C : W →ₗ[ZMod 2] W →ₗ[ZMod 2] ZMod 2
  inc : W →ₗ[ZMod 2] S
  res : S →ₗ[ZMod 2] V
  cor : V →ₗ[ZMod 2] W
  inc_inj : Function.Injective inc
  res_inj : Function.Injective res
  res_image : ∀ v, v ∈ LinearMap.range res ↔ σ v = v
  trace_eq : ∀ v, res (inc (cor v)) = v + σ v
  duality : finrank (ZMod 2) S = b + finrank (ZMod 2) W
  kramer : LinearMap.range cor = LinearMap.ker C
  alt : ∀ x, C x x = 0

attribute [instance] QuadraticData.addS QuadraticData.modS QuadraticData.finS
  QuadraticData.addW QuadraticData.modW QuadraticData.finW
  QuadraticData.addV QuadraticData.modV QuadraticData.finV

namespace QuadraticData

variable (d : QuadraticData)

/-- The size of the fixed group follows from the dimension of the sum
condition and the image and injectivity of restriction. -/
theorem fixed_order :
    Nat.card {v // d.σ v = v} = 2 ^ d.b * Nat.card d.W := by
  let e : d.S ≃ {v // d.σ v = v} :=
    (LinearEquiv.ofInjective d.res d.res_inj).toEquiv.trans
      (Equiv.subtypeEquivRight d.res_image)
  rw [← Nat.card_congr e, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := d.S),
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := d.W), d.duality, pow_add,
    Nat.card_eq_fintype_card, ZMod.card]

/-- Every term involving independent pairs is exposed as a real count
before taking averages. -/
theorem total_order :
    (Nat.card d.V : ℝ) = 2 ^ d.b + 3 * (2 ^ d.b * ((Nat.card d.W : ℝ) - 1)) +
      2 ^ d.b * independentPairCount d.C 0 - 2 ^ d.b * independentPairCount d.C 1 := by
  have hc := basechange_characters d.b d.σ (d.res.comp d.inc) d.cor d.C
    (d.res_inj.comp d.inc_inj) d.trace_eq d.fixed_order d.kramer
  rw [hc.2, signed_pairs_split d.C d.alt]
  ring

theorem outside_order :
    (Nat.card {v // d.σ v ≠ v} : ℝ) =
      (Nat.card d.V : ℝ) - Nat.card {v // d.σ v = v} := by
  let := Fintype.ofFinite d.V
  simp only [Nat.card_eq_fintype_card, ne_eq, Fintype.card_subtype_compl]
  rw [Nat.cast_sub (Fintype.card_subtype_le _)]

end QuadraticData

/-- Conditional mean sizes in Theorem `basechange`, including the mean
number of nonfixed elements. Linear functionals `avg n` can encode weighted
averages over finite height ranges of a varying family. The hypotheses are
the norm-index moment, the nonzero single-class moment, the total weighted
independent-pair moment, and lower bounds for the two sign pieces. No
convergence hypothesis is imposed separately on either piece. -/
theorem basechange_limits {A X : Type*} {l : Filter X}
    (d : A → QuadraticData) (avg : X → (A → ℝ) →ₗ[ℝ] ℝ)
    (G T : ℝ)
    (norm : Tendsto (fun n => avg n (fun a => 2 ^ (d a).b)) l (𝓝 G))
    (single : Tendsto (fun n => avg n
      (fun a => 2 ^ (d a).b * ((Nat.card (d a).W : ℝ) - 1))) l (𝓝 2))
    (pairs : Tendsto (fun n => ∑ i : ZMod 2, avg n
      (fun a => 2 ^ (d a).b * independentPairCount (d a).C i)) l (𝓝 T))
    (lower : ∀ i : ZMod 2, ∀ b < T / 2, ∀ᶠ n in l,
      b < avg n (fun a => 2 ^ (d a).b * independentPairCount (d a).C i)) :
    Tendsto (fun n => avg n (fun a => (Nat.card (d a).V : ℝ))) l (𝓝 (G + 6)) ∧
    Tendsto (fun n => avg n
      (fun a => (Nat.card {v // (d a).σ v = v} : ℝ))) l (𝓝 (G + 2)) ∧
    Tendsto (fun n => avg n
      (fun a => (Nat.card {v // (d a).σ v ≠ v} : ℝ))) l (𝓝 4) := by
  let w (a : A) : ℝ := 2 ^ (d a).b
  let s (a : A) : ℝ := w a * ((Nat.card (d a).W : ℝ) - 1)
  let p (i : ZMod 2) (a : A) := w a * independentPairCount (d a).C i
  have fair (i : ZMod 2) : Tendsto (fun n => avg n (p i)) l (𝓝 (T / 2)) := by
    refine partition_limit (fun n i => avg n (p i)) (fun _ => T / 2) ?_ lower i
    simpa [ZMod.card, p, w, show 2 * (T / 2) = T by ring] using pairs
  have full : Tendsto (fun n => avg n (fun a => (Nat.card (d a).V : ℝ))) l (𝓝 (G + 6)) := by
    have h := ((norm.add (single.const_mul 3)).add (fair 0)).sub (fair 1)
    rw [show G + 3 * 2 + T / 2 - T / 2 = G + 6 by ring] at h
    apply h.congr'
    filter_upwards with n
    have he : (fun a => (Nat.card (d a).V : ℝ)) = w + (3 : ℝ) • s + p 0 - p 1 :=
      funext fun a => (d a).total_order
    rw [he, map_sub, map_add, map_add, map_smul]
    rfl
  have fixed : Tendsto (fun n => avg n
      (fun a => (Nat.card {v // (d a).σ v = v} : ℝ))) l (𝓝 (G + 2)) := by
    apply (norm.add single).congr'
    filter_upwards with n
    have he : (fun a => (Nat.card {v // (d a).σ v = v} : ℝ)) = w + s := by
      funext a
      rw [(d a).fixed_order]
      push_cast
      simp only [Pi.add_apply, s, w]
      ring
    rw [he, map_add]
  refine ⟨full, fixed, ?_⟩
  have h := full.sub fixed
  rw [show G + 6 - (G + 2) = 4 by ring] at h
  apply h.congr'
  filter_upwards with n
  rw [← map_sub]
  exact congrArg (avg n) (funext fun a => (d a).outside_order.symm)

end
end Nilsson
