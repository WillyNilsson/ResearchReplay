module

public import Nilsson.KugaDual

/-! Simultaneous invariance of the inverse form under an isometry,
evaluated against an arbitrary bilinear map. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module LinearMap

variable {K T : Type*} [Field K] [CharZero K] [AddCommGroup T] [Module K T]
    [FiniteDimensional K T] (Q : QuadraticForm K T) (hn : Regular Q)

local notation "C" => CliffordAlgebra Q
variable {I : Type*} [Fintype I] (b : Basis I K T)

variable (g : T ≃ₗ[K] T) (hg : ∀ t, Q (g t) = Q t)

include hg in
omit [CharZero K] in
theorem moved_dual (x : T) :
    ∑ i, Q.polarBilin x (g (b i)) • g (recip Q hn b i) = x := by
  obtain ⟨y,rfl⟩ := g.surjective x
  have he := congrArg g (dual_sum Q hn b y)
  rw [map_sum] at he
  refine Eq.trans ?_ he
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,polar_map Q g hg,polar_swap]

include hg in
omit [CharZero K] in
theorem contraction {V : Type*} [AddCommGroup V] [Module K V] (B : T →ₗ[K] T →ₗ[K] V) :
    ∑ i, B (g (b i)) (g (recip Q hn b i)) = ∑ i, B (b i) (recip Q hn b i) := by
  let d := recip Q hn b
  calc
    _ = ∑ i, ∑ j, Q.polarBilin (d j) (g (b i)) • B (b j) (g (d i)) := by
      apply Finset.sum_congr rfl
      intro i _
      have h := congrArg (fun x => B x (g (d i))) (sum_dual Q hn b (g (b i)))
      simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply] at h
      exact h.symm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      have h := congrArg (B (b j)) (moved_dual Q hn b g hg (d j))
      simp only [map_sum,map_smul] at h
      exact h

end Nilsson.Kuga
