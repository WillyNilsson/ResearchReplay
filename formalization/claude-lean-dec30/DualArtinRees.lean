import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
Abstract "exact delay step" behind formula (6) of the manuscript (Section 6).

Setting: `U a`, `V a` descending families of submodules of a common module with
`V a ≤ U a`, and for each `a`, eventually in `b`, `U b ≤ V a` (abstract Artin–Rees).
The defect at `(a,b)` is `U a / (V a + (U a ∩ U b))`; its denominator is `den U V a b`.
In the paper `U a = I^(a) = I ∩ n^a C^p` and `V a = n^a I`.
-/

namespace DualArtinRees

section General

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Denominator of the defect: `V a + (U a ∩ U b)`. -/
def den (U V : ℕ → Submodule R M) (a b : ℕ) : Submodule R M := V a ⊔ (U a ⊓ U b)

/-- Monotonicity in `b`: the denominators decrease as `b` grows. -/
theorem den_antitone {U : ℕ → Submodule R M} (V : ℕ → Submodule R M)
    (hU : Antitone U) (a : ℕ) {b b' : ℕ} (h : b ≤ b') :
    den U V a b' ≤ den U V a b :=
  sup_le_sup_left (inf_le_inf_left _ (hU h)) _

theorem den_le {U V : ℕ → Submodule R M} (hVU : ∀ a, V a ≤ U a) (a b : ℕ) :
    den U V a b ≤ U a :=
  sup_le (hVU a) inf_le_left

theorem den_eq_V_iff {U : ℕ → Submodule R M} (V : ℕ → Submodule R M)
    (hU : Antitone U) {a b : ℕ} (hab : a ≤ b) :
    den U V a b = V a ↔ U b ≤ V a := by
  unfold den
  rw [inf_eq_right.mpr (hU hab)]
  exact sup_eq_left

/-- Uniform stabilization of denominators with delay `c` (indices `a ≥ 1`, `b ≥ a + c`). -/
def StableDen (U V : ℕ → Submodule R M) (c : ℕ) : Prop :=
  ∀ a, 1 ≤ a → ∀ b, a + c ≤ b → den U V a b = den U V a (a + c)

/-- The Artin–Rees type inclusion `U (a+c) ≤ V a` for all `a ≥ 1`. -/
def Inclusion (U V : ℕ → Submodule R M) (c : ℕ) : Prop :=
  ∀ a, 1 ≤ a → U (a + c) ≤ V a

theorem stableDen_iff {U V : ℕ → Submodule R M} (hU : Antitone U)
    (hev : ∀ a, ∃ b₀, ∀ b, b₀ ≤ b → U b ≤ V a) (c : ℕ) :
    StableDen U V c ↔ Inclusion U V c := by
  constructor
  · intro h a ha
    obtain ⟨b₀, hb₀⟩ := hev a
    have h1 := h a ha (max b₀ (a + c)) (le_max_right _ _)
    have h2 : den U V a (max b₀ (a + c)) = V a :=
      (den_eq_V_iff V hU (le_trans (Nat.le_add_right a c) (le_max_right _ _))).mpr
        (hb₀ _ (le_max_left _ _))
    rw [h2] at h1
    exact (den_eq_V_iff V hU (Nat.le_add_right a c)).mp h1.symm
  · intro h a ha b hb
    rw [(den_eq_V_iff V hU (le_trans (Nat.le_add_right a c) hb)).mpr
          (le_trans (hU hb) (h a ha)),
        (den_eq_V_iff V hU (Nat.le_add_right a c)).mpr (h a ha)]

/-- Scope: the least uniform stabilization delay of denominators equals the least `c`
with `U (a+c) ≤ V a` for every `a ≥ 1`. -/
theorem isLeast_delay_iff {U V : ℕ → Submodule R M} (hU : Antitone U)
    (hev : ∀ a, ∃ b₀, ∀ b, b₀ ≤ b → U b ≤ V a) (n : ℕ) :
    IsLeast {c | StableDen U V c} n ↔ IsLeast {c | Inclusion U V c} n := by
  have : {c | StableDen U V c} = {c | Inclusion U V c} :=
    Set.ext fun c => stableDen_iff hU hev c
  rw [this]

end General

section FinDim

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]

/-- Dimension of the defect quotient `U a / (V a + (U a ∩ U b))`. -/
noncomputable def defect (U V : ℕ → Submodule K M) (a b : ℕ) : ℕ :=
  Module.finrank K (↥(U a) ⧸ (den U V a b).comap (U a).subtype)

theorem quot_finrank_eq_iff {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    {N₁ N₂ : Submodule K W} (hle : N₁ ≤ N₂) :
    Module.finrank K (W ⧸ N₁) = Module.finrank K (W ⧸ N₂) ↔ N₁ = N₂ := by
  have e1 := Submodule.finrank_quotient_add_finrank N₁
  have e2 := Submodule.finrank_quotient_add_finrank N₂
  constructor
  · intro h
    apply Submodule.eq_of_le_of_finrank_eq hle
    omega
  · rintro rfl
    rfl

theorem comap_inj {p D₁ D₂ : Submodule K M} (h1 : D₁ ≤ p) (h2 : D₂ ≤ p)
    (h : D₁.comap p.subtype = D₂.comap p.subtype) : D₁ = D₂ := by
  have e1 := Submodule.map_comap_subtype p D₁
  have e2 := Submodule.map_comap_subtype p D₂
  rw [inf_eq_right.mpr h1] at e1
  rw [inf_eq_right.mpr h2] at e2
  calc D₁ = (D₁.comap p.subtype).map p.subtype := e1.symm
    _ = (D₂.comap p.subtype).map p.subtype := by rw [h]
    _ = D₂ := e2

/-- Monotonicity of the defect dimension in `b`. -/
theorem defect_mono {U V : ℕ → Submodule K M} (hU : Antitone U) (a : ℕ) {b b' : ℕ}
    (h : b ≤ b') : defect U V a b ≤ defect U V a b' := by
  unfold defect
  have hle : (den U V a b').comap (U a).subtype ≤ (den U V a b).comap (U a).subtype :=
    Submodule.comap_mono (den_antitone V hU a h)
  have e1 := Submodule.finrank_quotient_add_finrank ((den U V a b').comap (U a).subtype)
  have e2 := Submodule.finrank_quotient_add_finrank ((den U V a b).comap (U a).subtype)
  have m := Submodule.finrank_mono hle
  omega

theorem defect_eq_iff {U V : ℕ → Submodule K M} (hU : Antitone U) (hVU : ∀ a, V a ≤ U a)
    {a b b' : ℕ} (hbb : b ≤ b') :
    defect U V a b' = defect U V a b ↔ den U V a b' = den U V a b := by
  unfold defect
  constructor
  · intro h
    have hle : (den U V a b').comap (U a).subtype ≤ (den U V a b).comap (U a).subtype :=
      Submodule.comap_mono (den_antitone V hU a hbb)
    exact comap_inj (den_le hVU a b') (den_le hVU a b) ((quot_finrank_eq_iff hle).mp h)
  · intro h
    rw [h]

/-- Uniform stabilization of defect dimensions with delay `c`. -/
def StableDim (U V : ℕ → Submodule K M) (c : ℕ) : Prop :=
  ∀ a, 1 ≤ a → ∀ b, a + c ≤ b → defect U V a b = defect U V a (a + c)

theorem stableDim_iff {U V : ℕ → Submodule K M} (hU : Antitone U) (hVU : ∀ a, V a ≤ U a)
    (hev : ∀ a, ∃ b₀, ∀ b, b₀ ≤ b → U b ≤ V a) (c : ℕ) :
    StableDim U V c ↔ Inclusion U V c := by
  rw [← stableDen_iff hU hev c]
  constructor
  · intro h a ha b hb
    exact (defect_eq_iff hU hVU hb).mp (h a ha b hb)
  · intro h a ha b hb
    exact (defect_eq_iff hU hVU hb).mpr (h a ha b hb)

/-- Scope: in finite dimension, the least uniform delay for stabilization of the defect
dimensions equals the least `c` with `U (a+c) ≤ V a` for all `a ≥ 1`. -/
theorem isLeast_dim_delay_iff {U V : ℕ → Submodule K M} (hU : Antitone U)
    (hVU : ∀ a, V a ≤ U a) (hev : ∀ a, ∃ b₀, ∀ b, b₀ ≤ b → U b ≤ V a) (n : ℕ) :
    IsLeast {c | StableDim U V c} n ↔ IsLeast {c | Inclusion U V c} n := by
  have : {c | StableDim U V c} = {c | Inclusion U V c} :=
    Set.ext fun c => stableDim_iff hU hVU hev c
  rw [this]

/-- Scope: if `V a ≤ U (a+1)`, the consecutive defect at `b = a+1` is the graded piece
`U a / U (a+1)`, and its dimension is `dim U a - dim U (a+1)`. -/
theorem defect_succ {U V : ℕ → Submodule K M} (hU : Antitone U) (a : ℕ)
    (hV : V a ≤ U (a + 1)) :
    den U V a (a + 1) = U (a + 1) ∧
    defect U V a (a + 1) = Module.finrank K (↥(U a) ⧸ (U (a + 1)).comap (U a).subtype) ∧
    defect U V a (a + 1) + Module.finrank K (U (a + 1)) = Module.finrank K (U a) := by
  have hd : den U V a (a + 1) = U (a + 1) := by
    unfold den
    rw [inf_eq_right.mpr (hU (Nat.le_succ a))]
    exact sup_eq_right.mpr hV
  have hq : defect U V a (a + 1) =
      Module.finrank K (↥(U a) ⧸ (U (a + 1)).comap (U a).subtype) := by
    unfold defect
    rw [hd]
  refine ⟨hd, hq, ?_⟩
  have e := Submodule.finrank_quotient_add_finrank ((U (a + 1)).comap (U a).subtype)
  rw [(Submodule.comapSubtypeEquivOfLe (hU (Nat.le_succ a))).finrank_eq] at e
  rw [hq]
  exact e

end FinDim

end DualArtinRees

#print axioms DualArtinRees.isLeast_delay_iff
#print axioms DualArtinRees.isLeast_dim_delay_iff
#print axioms DualArtinRees.defect_succ
#print axioms DualArtinRees.defect_mono
