module

public import Nilsson.KugaParts

/-! The even center of a nondegenerate finite Clifford algebra consists of
scalars. In fact it is enough to commute with the basis vectors. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module

variable {K T I : Type*} [Field K] [CharZero K] [AddCommGroup T] [Module K T]
    (Q : QuadraticForm K T) (v : I → T)
    (orth : ∀ i j, i ≠ j → Q.IsOrtho (v i) (v j))
    (nonzero : ∀ i, Q (v i) ≠ 0)

include orth nonzero in
theorem erase [DecidableEq I] {S : Finset I} {i : I} (hi : i ∉ S)
    {x : CliffordAlgebra Q} (hx : x ∈ part Q v (insert i S))
    (hc : x * ι Q (v i) = ι Q (v i) * involute x) :
    x ∈ part Q v S := by
  obtain ⟨a,ha,b,hb,rfl⟩ := decompose Q v orth hi hx
  rw [add_mul,map_add,mul_add,map_mul,involute_ι,neg_mul,mul_neg,
    mul_assoc,slide Q v orth hi ha,slide Q v orth hi hb,add_right_inj] at hc
  have he : ι Q (v i) * (ι Q (v i) * involute b) = 0 := by
    have hh := eq_neg_iff_add_eq_zero.mp hc
    rw [← two_smul K] at hh
    rw [← inv_smul_smul₀ (two_ne_zero : (2:K) ≠ 0)
      (ι Q (v i) * (ι Q (v i) * involute b)),hh,smul_zero]
  rw [← mul_assoc,ι_sq_scalar,← Algebra.smul_def] at he
  have hz : involute b = 0 := by
    rw [← inv_smul_smul₀ (nonzero i) (involute b),he,smul_zero]
  have hv : b = 0 := by rw [← involute_involute b,hz,map_zero]
  rwa [hv,mul_zero,add_zero]

include orth nonzero in
theorem scalar_part {S : Finset I} {x : CliffordAlgebra Q}
    (hx : x ∈ part Q v S) (hc : ∀ i, x * ι Q (v i) = ι Q (v i) * involute x) :
    ∃ c : K, algebraMap K _ c = x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    apply Algebra.mem_bot.mp
    have he : part Q v ∅ ≤ ⊥ := Algebra.adjoin_le (by simp)
    exact he hx
  | @insert i S hi ih => exact ih (erase Q v orth nonzero hi hx (hc i))

omit [CharZero K] in
theorem basis_full [Fintype I] (b : Basis I K T) : part Q b Finset.univ = ⊤ := by
  apply top_unique
  rw [← adjoin_range_ι (Q := Q)]
  apply Algebra.adjoin_le
  rintro _ ⟨x,rfl⟩
  have hx : x ∈ Submodule.span K (Set.range b) := by rw [b.span_eq]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    exact Algebra.subset_adjoin ⟨i,Finset.mem_univ _,rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul a y _ hy =>
    rw [map_smul]
    exact (part Q b Finset.univ).smul_mem hy _

theorem scalar_basis [Fintype I] (b : Basis I K T)
    (ho : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (hn : ∀ i, Q (b i) ≠ 0)
    {x : CliffordAlgebra Q} (he : involute x = x) (hc : ∀ t, x * ι Q t = ι Q t * x) :
    ∃ c : K, algebraMap K _ c = x :=
  scalar_part Q b ho hn (S := Finset.univ) (by rw [basis_full]; trivial)
    (by intro i; rw [he,hc])

end Nilsson.Kuga
