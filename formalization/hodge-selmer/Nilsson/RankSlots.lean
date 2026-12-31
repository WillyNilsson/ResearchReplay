module

public import Nilsson.RankSpread
public import Nilsson.RankCorner

/-! The two-slot computation of the action algebra in Lemma spread.
The ambient term and the diagonal scalar come from geometric localization. -/
@[expose] public section
noncomputable section
namespace Nilsson.CycleRank.Strings
open Module LinearMap

variable {K E W : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    [Module ℚ E] [IsScalarTower ℚ K E] [AddCommGroup W] [Module K W]
    [Module ℚ W] [IsScalarTower ℚ K W] {r : ℕ}
    (S : Strings K E (r+1)) (A : Subalgebra ℚ (End K E))

/-- The slot is H^r(X) × W where W denotes vanishing cohomology.
The projection formula here includes the vanishing of the Gysin map on W. -/
structure Slots (W : Type*) [AddCommGroup W] [Module K W]
    [Module ℚ W] [IsScalarTower ℚ K W] (d : ℕ) where
  positive : 0 < d
  alg : Subalgebra ℚ (End K ((S.grade r) × W))
  pull : E →ₗ[K] ((S.grade r) × W)
  push : ((S.grade r) × W) →ₗ[K] E
  restrict : ∀ x : S.grade r, pull x = (x,0)
  projection : ∀ x : ((S.grade r) × W), push x = (d:K) • S.L x.1
  ambient : ∀ z ∈ A, S.Lowers z 1 → pull.comp (z.comp push) ∈ alg
  localization : ∀ y ∈ alg, ∃ c : ℚ, ∃ z ∈ A, S.Lowers z 1 ∧
    y = c • 1 + pull.comp (z.comp push)

namespace Slots
variable {S A} {d : ℕ} (T : S.Slots A W d) (hL : S.L ∈ A)

theorem ambient_eq {z : End K E} {f : End K (S.grade r)}
    (he : ∀ x : S.grade r, (f x).val = z (S.L x)) :
    T.pull.comp (z.comp T.push) = (d:ℚ) • CycleRank.block W (0:ℚ) f := by
  apply LinearMap.ext
  intro x
  rw [comp_apply,comp_apply,T.projection,map_smul,← he,map_smul,T.restrict]
  simp [CycleRank.block,Nat.cast_smul_eq_nsmul]

theorem block_eq (c : ℚ) (x : End K (S.grade r)) :
    CycleRank.block W c x = c • 1 + CycleRank.block W (0:ℚ) x := by
  apply LinearMap.ext
  intro y
  have h₁ : (c:K) • y.1 = c • y.1 := by
    simpa using (IsScalarTower.algebraMap_smul K c y.1)
  have h₂ : (c:K) • y.2 = c • y.2 := by
    simpa using (IsScalarTower.algebraMap_smul K c y.2)
  apply Prod.ext <;> simp [CycleRank.block,h₁,h₂]

theorem diagonal_eq (c : ℚ) (x : End K (S.grade r)) :
    CycleRank.block W c ((d:ℚ) • x) = c • 1 + (d:ℚ) • CycleRank.block W (0:ℚ) x := by
  rw [block_eq]
  apply congrArg
  apply LinearMap.ext
  intro y
  simp [CycleRank.block]

theorem supported {f : End K (S.grade r)} (hf : f ∈ S.full A hL r) :
    CycleRank.block W (0:ℚ) f ∈ T.alg := by
  obtain ⟨z,hz,hl,he⟩ := hf
  have ha := T.ambient z hz hl
  rw [T.ambient_eq he] at ha
  have hv : (d:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr T.positive.ne'
  simpa only [inv_smul_smul₀ hv] using T.alg.smul_mem ha (d:ℚ)⁻¹

/-- Equation (endo), including the reverse inclusion. -/
theorem endo (y : End K ((S.grade r) × W)) :
    y ∈ T.alg ↔ ∃ c : ℚ, ∃ f ∈ S.full A hL r, y = CycleRank.block W c f := by
  constructor
  · intro hy
    obtain ⟨c,z,hz,hl,rfl⟩ := T.localization y hy
    obtain ⟨f,hf,he⟩ := S.realizes A hL r hz hl
    exact ⟨c,(d:ℚ) • f,SMulMemClass.smul_mem _ hf,by rw [T.ambient_eq he,diagonal_eq]⟩
  rintro ⟨c,f,hf,rfl⟩
  rw [block_eq]
  exact T.alg.add_mem (T.alg.smul_mem T.alg.one_mem c) (T.supported hL hf)

end Slots
end Nilsson.CycleRank.Strings
