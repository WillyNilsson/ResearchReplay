import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Linarith

/-!
# Filtrations versus adic filtrations

Setting (cf. §5 of the source): `F i` is a descending chain of submodules of `M` with
`F 0 = ⊤` and `F i = ⊥` for `i ≥ n`. Two hypotheses are assumed:
* `m • F i ≤ F (i+1)` for all `i`;
* `F (i+1) ≤ m • F i ⊔ F (i+2)` whenever `d ≤ i` and `i + 2 ≤ n`.

We prove `F (i+1) = m • F i` for `i ≥ d` by backwards induction, and
`m^i • ⊤ ≤ F i ≤ m^(i-d) • ⊤` for all `i`. For a surjective linear map `f : M → N`
with `ker f ≤ F i` and `a + d ≤ i`, we show that `f` induces a bijection
`M ⧸ m^a M → N ⧸ m^a N`. No noetherian hypothesis is used.
-/

namespace AdicFiltration

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Backwards induction: `F (i+1) = m • F i` for all `i ≥ d`. -/
theorem filtration_eq (m : Ideal R) (F : ℕ → Submodule R M) (n d : ℕ)
    (hanti : ∀ i, F (i+1) ≤ F i)
    (hbot : ∀ i, n ≤ i → F i = ⊥)
    (hmul : ∀ i, m • F i ≤ F (i+1))
    (hstep : ∀ i, d ≤ i → i + 2 ≤ n → F (i+1) ≤ m • F i ⊔ F (i+2))
    (i : ℕ) (hi : d ≤ i) : F (i+1) = m • F i := by
  have hlast : ∀ i, n ≤ i + 1 → F (i+1) = m • F i := fun i h =>
    le_antisymm (by rw [hbot (i+1) h]; exact bot_le) (hmul i)
  have key : ∀ k i, d ≤ i → n ≤ i + 1 + k → F (i+1) = m • F i := by
    intro k
    induction k with
    | zero => intro i _ hn; exact hlast i (by omega)
    | succ k ih =>
      intro i hi hn
      by_cases h : n ≤ i + 1
      · exact hlast i h
      · apply le_antisymm
        · have e := ih (i+1) (by omega) (by omega)
          calc F (i+1) ≤ m • F i ⊔ F (i+2) := hstep i hi (by omega)
            _ ≤ m • F i := by
              apply sup_le le_rfl
              show F (i+1+1) ≤ m • F i
              rw [e]
              exact Submodule.smul_mono le_rfl (hanti i)
        · exact hmul i
  exact key n i hi (by omega)

/-- Lower bound `m^i • ⊤ ≤ F i`. -/
theorem pow_le_filtration (m : Ideal R) (F : ℕ → Submodule R M)
    (hzero : F 0 = ⊤) (hmul : ∀ i, m • F i ≤ F (i+1)) (i : ℕ) :
    m ^ i • (⊤ : Submodule R M) ≤ F i := by
  induction i with
  | zero => rw [hzero]; exact le_top
  | succ i ih =>
    rw [pow_succ', Submodule.mul_smul]
    exact le_trans (Submodule.smul_mono le_rfl ih) (hmul i)

/-- Upper bound `F i ≤ m^(i-d) • ⊤`. -/
theorem filtration_le_pow (m : Ideal R) (F : ℕ → Submodule R M) (n d : ℕ)
    (hanti : ∀ i, F (i+1) ≤ F i)
    (hbot : ∀ i, n ≤ i → F i = ⊥)
    (hmul : ∀ i, m • F i ≤ F (i+1))
    (hstep : ∀ i, d ≤ i → i + 2 ≤ n → F (i+1) ≤ m • F i ⊔ F (i+2))
    (i : ℕ) : F i ≤ m ^ (i - d) • (⊤ : Submodule R M) := by
  have aux : ∀ j, F (d + j) ≤ m ^ j • (⊤ : Submodule R M) := by
    intro j
    induction j with
    | zero =>
      rw [Nat.add_zero, pow_zero, Ideal.one_eq_top, Submodule.top_smul]
      exact le_top
    | succ j ih =>
      rw [← Nat.add_assoc,
        filtration_eq m F n d hanti hbot hmul hstep (d + j) (by omega),
        pow_succ', Submodule.mul_smul]
      exact Submodule.smul_mono le_rfl ih
  by_cases h : d ≤ i
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    exact aux j
  · have h0 : i - d = 0 := by omega
    rw [h0, pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    exact le_top

/-- The preimage of `m^a N` under `f` is `m^a M`. -/
theorem comap_adic_eq (m : Ideal R) (F : ℕ → Submodule R M) (n d : ℕ)
    (hanti : ∀ i, F (i+1) ≤ F i)
    (hbot : ∀ i, n ≤ i → F i = ⊥)
    (hmul : ∀ i, m • F i ≤ F (i+1))
    (hstep : ∀ i, d ≤ i → i + 2 ≤ n → F (i+1) ≤ m • F i ⊔ F (i+2))
    (f : M →ₗ[R] N) (hf : Function.Surjective f) (i a : ℕ)
    (hker : LinearMap.ker f ≤ F i) (hai : a + d ≤ i) :
    Submodule.comap f (m ^ a • (⊤ : Submodule R N)) = m ^ a • (⊤ : Submodule R M) := by
  have hmap : Submodule.map f (m ^ a • (⊤ : Submodule R M)) = m ^ a • (⊤ : Submodule R N) := by
    rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hf]
  have hpow : m ^ (i - d) ≤ m ^ a := by
    obtain ⟨k, hk⟩ : ∃ k, i - d = a + k := ⟨i - d - a, by omega⟩
    rw [hk]
    first
      | exact Ideal.pow_le_pow_right (by omega)
      | (rw [pow_add]; exact Ideal.mul_le_right (I := m ^ a) (J := m ^ k))
      | (rw [pow_add]; exact Ideal.mul_le.mpr fun x hx y _ => Ideal.mul_mem_right y _ hx)
  rw [← hmap, Submodule.comap_map_eq]
  apply sup_eq_left.mpr
  calc LinearMap.ker f ≤ F i := hker
    _ ≤ m ^ (i - d) • (⊤ : Submodule R M) :=
        filtration_le_pow m F n d hanti hbot hmul hstep i
    _ ≤ m ^ a • (⊤ : Submodule R M) := Submodule.smul_mono hpow le_rfl

/-- Equivalent coset membership tests. -/
theorem adic_mem_iff (m : Ideal R) (F : ℕ → Submodule R M) (n d : ℕ)
    (hanti : ∀ i, F (i+1) ≤ F i)
    (hbot : ∀ i, n ≤ i → F i = ⊥)
    (hmul : ∀ i, m • F i ≤ F (i+1))
    (hstep : ∀ i, d ≤ i → i + 2 ≤ n → F (i+1) ≤ m • F i ⊔ F (i+2))
    (f : M →ₗ[R] N) (hf : Function.Surjective f) (i a : ℕ)
    (hker : LinearMap.ker f ≤ F i) (hai : a + d ≤ i) (x y : M) :
    f x - f y ∈ m ^ a • (⊤ : Submodule R N) ↔ x - y ∈ m ^ a • (⊤ : Submodule R M) := by
  rw [← map_sub, ← Submodule.mem_comap,
    comap_adic_eq m F n d hanti hbot hmul hstep f hf i a hker hai]

/-- Scope: the full statement of the excerpt's filtration argument in module form:
(1) `F (i+1) = m • F i` for `i ≥ d`; (2) `m^i • ⊤ ≤ F i ≤ m^(i-d) • ⊤` for all `i`;
(3) for surjective `f` with `ker f ≤ F i`, `a + d ≤ i`: equivalent coset tests,
and the induced map `M ⧸ m^a M → N ⧸ m^a N` is bijective. -/
theorem adic_filtration_main (m : Ideal R) (F : ℕ → Submodule R M) (n d : ℕ)
    (hanti : ∀ i, F (i+1) ≤ F i)
    (hzero : F 0 = ⊤)
    (hbot : ∀ i, n ≤ i → F i = ⊥)
    (hmul : ∀ i, m • F i ≤ F (i+1))
    (hstep : ∀ i, d ≤ i → i + 2 ≤ n → F (i+1) ≤ m • F i ⊔ F (i+2)) :
    (∀ i, d ≤ i → F (i+1) = m • F i) ∧
    (∀ i, m ^ i • (⊤ : Submodule R M) ≤ F i ∧ F i ≤ m ^ (i - d) • (⊤ : Submodule R M)) ∧
    (∀ (f : M →ₗ[R] N) (hf : Function.Surjective f) (i a : ℕ)
      (hker : LinearMap.ker f ≤ F i) (hai : a + d ≤ i),
      (∀ x y : M, f x - f y ∈ m ^ a • (⊤ : Submodule R N) ↔
          x - y ∈ m ^ a • (⊤ : Submodule R M)) ∧
      Function.Bijective
        (Submodule.mapQ (m ^ a • (⊤ : Submodule R M)) (m ^ a • (⊤ : Submodule R N)) f
          (comap_adic_eq m F n d hanti hbot hmul hstep f hf i a hker hai).ge)) := by
  refine ⟨filtration_eq m F n d hanti hbot hmul hstep, fun i =>
    ⟨pow_le_filtration m F hzero hmul i, filtration_le_pow m F n d hanti hbot hmul hstep i⟩,
    ?_⟩
  intro f hf i a hker hai
  have hmem := adic_mem_iff m F n d hanti hbot hmul hstep f hf i a hker hai
  refine ⟨hmem, ?_, ?_⟩
  · intro u v huv
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rw [Submodule.mapQ_apply, Submodule.mapQ_apply, Submodule.Quotient.eq] at huv
    rw [Submodule.Quotient.eq]
    exact (hmem x y).mp huv
  · intro w
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    obtain ⟨x, rfl⟩ := hf z
    exact ⟨Submodule.Quotient.mk x, by rw [Submodule.mapQ_apply]⟩

end AdicFiltration

#print axioms AdicFiltration.adic_filtration_main
