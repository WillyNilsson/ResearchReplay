module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.Nat.Dist
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Rank failure over a finite field

A finite counting argument for linear maps. For a fixed nonzero vector, the
family need only attain all values there. We use this first on the full map
space and then on its transposes. No measure-theoretic inputs are needed.
-/

public section

namespace Nilsson

open Module

private theorem card_nonzero (X : Type*) [Zero X] [Finite X] :
    Nat.card {x : X // x ≠ 0} = Nat.card X - 1 := by
  classical
  let := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Set.card_ne_eq (0 : X)

variable {𝕜 : Type*} [Field 𝕜] [Finite 𝕜]
variable {V : Type*} [AddCommGroup V] [Module 𝕜 V] [Finite V]
variable {W : Type*} [AddCommGroup W] [Module 𝕜 W]

/-- Count a family of failures by choosing a line in each kernel. This applies to
any linear parameter space when evaluation at each nonzero vector is surjective.
The factor `q - 1` on the left accounts for every nonzero vector on the line. -/
theorem kernel_family_bound {L : Type*} [AddCommGroup L] [Module 𝕜 L] [Finite L]
    (e : L →ₗ[𝕜] V →ₗ[𝕜] W)
    (he : ∀ x : V, x ≠ 0 → Function.Surjective fun a => e a x)
    (bad : L → Prop)
    (hb : ∀ a, bad a → finrank 𝕜 (LinearMap.range (e a)) < finrank 𝕜 V) :
    Nat.card {a // bad a} * (Nat.card 𝕜 - 1) * Nat.card W ≤
      Nat.card L * (Nat.card V - 1) := by
  classical
  have hw (a : {a // bad a}) : ∃ x : V, x ≠ 0 ∧ e a.val x = 0 := by
    by_contra hn
    have hi : Function.Injective (e a.val) := by
      intro x y heq
      by_contra hne
      exact hn ⟨x - y, sub_ne_zero.mpr hne, by rw [map_sub, heq, sub_self]⟩
    exact (hb a.val a.property).ne (LinearMap.finrank_range_of_inj hi)
  choose x hx hz using hw
  have hs (v : {v : V // v ≠ 0}) (w : W) : ∃ b, e b v.val = w :=
    he v.val v.property w
  choose s hsec using hs
  let D := {a // bad a} × {c : 𝕜 // c ≠ 0} × W
  let v : D → {v : V // v ≠ 0} :=
    fun d => ⟨d.2.1.val • x d.1, smul_ne_zero d.2.1.property (hx d.1)⟩
  let encode : D → L × {v : V // v ≠ 0} :=
    fun d => (d.1.val + s (v d) d.2.2, v d)
  have read (d : D) : e (encode d).1 (encode d).2.val = d.2.2 := by
    change e (d.1.val + s (v d) d.2.2) (v d).val = d.2.2
    rw [map_add, LinearMap.add_apply, hsec]
    simp only [v, map_smul, hz, smul_zero, zero_add]
  have hi : Function.Injective encode := by
    intro d d' h
    have hv : v d = v d' := congrArg Prod.snd h
    have hy : d.2.2 = d'.2.2 := by rw [← read d, h, read]
    have ha : d.1 = d'.1 := by
      have h' : d.1.val + s (v d) d.2.2 = d'.1.val + s (v d') d'.2.2 :=
        congrArg Prod.fst h
      rw [hv, hy] at h'
      exact Subtype.ext (add_right_cancel h')
    have hc : d.2.1.val • x d.1 = d'.2.1.val • x d'.1 := congrArg Subtype.val hv
    rw [ha] at hc
    exact Prod.ext ha (Prod.ext (Subtype.ext (smul_left_injective 𝕜 (hx d'.1) hc)) hy)
  have h := Nat.card_le_card_of_injective encode hi
  simpa only [D, Nat.card_prod, card_nonzero, mul_assoc] using h

/-- A projective-line union bound. Write `q` for the field size, `m` for the
smaller dimension and `n` for the larger. The failure probability is at most
`(q^m - 1) / ((q - 1) * q^n)`, stated by cross multiplication. -/
theorem uniform_rank_bound_projective (𝕜 : Type*) (V : Type*) (W : Type*)
    [Field 𝕜] [Finite 𝕜] [AddCommGroup V] [Module 𝕜 V] [Finite V]
    [AddCommGroup W] [Module 𝕜 W] [Finite W] :
    Nat.card {f : V →ₗ[𝕜] W // finrank 𝕜 (LinearMap.range f) <
      min (finrank 𝕜 V) (finrank 𝕜 W)} *
      (Nat.card 𝕜 - 1) * Nat.card 𝕜 ^ max (finrank 𝕜 V) (finrank 𝕜 W) ≤
      Nat.card (V →ₗ[𝕜] W) * (Nat.card 𝕜 ^ min (finrank 𝕜 V) (finrank 𝕜 W) - 1) := by
  let : Finite (V →ₗ[𝕜] W) :=
    Finite.of_injective (fun f : V →ₗ[𝕜] W => (f : V → W)) DFunLike.coe_injective
  let bad (f : V →ₗ[𝕜] W) := finrank 𝕜 (LinearMap.range f) <
    min (finrank 𝕜 V) (finrank 𝕜 W)
  rcases le_total (finrank 𝕜 V) (finrank 𝕜 W) with hl | hl
  · have he (x : V) (hx : x ≠ 0) : Function.Surjective (fun f : V →ₗ[𝕜] W => f x) := by
      obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one 𝕜 hx
      exact fun y => ⟨φ.smulRight y, by simp [hφ]⟩
    have h := kernel_family_bound (𝕜 := 𝕜) (V := V) (W := W) LinearMap.id he bad
      (fun _ hf => lt_of_lt_of_le hf (min_le_left _ _))
    rw [Module.natCard_eq_pow_finrank (K := 𝕜) (V := W),
      Module.natCard_eq_pow_finrank (K := 𝕜) (V := V)] at h
    rw [max_eq_right hl]
    simpa only [bad, min_eq_left hl] using h
  · let : Finite (Dual 𝕜 W) :=
      Finite.of_injective (fun f : Dual 𝕜 W => (f : W → 𝕜)) DFunLike.coe_injective
    let : Finite (Dual 𝕜 V) :=
      Finite.of_injective (fun f : Dual 𝕜 V => (f : V → 𝕜)) DFunLike.coe_injective
    have he (φ : Dual 𝕜 W) (hφ : φ ≠ 0) :
        Function.Surjective (fun f : V →ₗ[𝕜] W => f.dualMap φ) := by
      obtain ⟨w, hw⟩ := surjective_of_ne_zero_of_finrank_eq_one
        (Module.finrank_self 𝕜) hφ 1
      intro ψ
      refine ⟨ψ.smulRight w, ?_⟩
      ext x
      simp [hw]
    have hb (f : V →ₗ[𝕜] W) (hf : bad f) :
        finrank 𝕜 (LinearMap.range f.dualMap) < finrank 𝕜 (Dual 𝕜 W) := by
      rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq]
      exact lt_of_lt_of_le hf (min_le_right _ _)
    have h := kernel_family_bound (𝕜 := 𝕜) (V := Dual 𝕜 W) (W := Dual 𝕜 V)
      Module.Dual.transpose he bad hb
    rw [Module.natCard_eq_pow_finrank (K := 𝕜) (V := Dual 𝕜 V),
      Module.natCard_eq_pow_finrank (K := 𝕜) (V := Dual 𝕜 W),
      Subspace.dual_finrank_eq, Subspace.dual_finrank_eq] at h
    rw [max_eq_left hl]
    simpa only [bad, min_eq_right hl] using h

/-- The gap bound for uniformly sampled linear maps, including zero dimensions.
Over the two-element field the multiplier on the left is `2^|dim V - dim W|`. -/
theorem uniform_rank_bound (𝕜 : Type*) (V : Type*) (W : Type*)
    [Field 𝕜] [Finite 𝕜] [AddCommGroup V] [Module 𝕜 V] [Finite V]
    [AddCommGroup W] [Module 𝕜 W] [Finite W] :
    Nat.card {f : V →ₗ[𝕜] W // finrank 𝕜 (LinearMap.range f) <
      min (finrank 𝕜 V) (finrank 𝕜 W)} *
      Nat.card 𝕜 ^ Nat.dist (finrank 𝕜 V) (finrank 𝕜 W) ≤ Nat.card (V →ₗ[𝕜] W) := by
  have hq : 1 < Nat.card 𝕜 := Finite.one_lt_card
  have step (b q m n t : ℕ) (hq : 1 < q)
      (h : b * (q - 1) * q ^ max m n ≤ t * (q ^ min m n - 1)) :
      b * q ^ Nat.dist m n ≤ t := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < q ^ min m n from pow_pos (by omega) _)
    calc
      b * q ^ Nat.dist m n * q ^ min m n = b * q ^ max m n := by
        rw [mul_assoc, ← pow_add, Nat.dist_eq_max_sub_min,
          Nat.sub_add_cancel min_le_max]
      _ ≤ b * (q - 1) * q ^ max m n :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
      _ ≤ t * (q ^ min m n - 1) := h
      _ ≤ t * q ^ min m n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  exact step _ _ _ _ _ hq (uniform_rank_bound_projective 𝕜 V W)

end Nilsson
