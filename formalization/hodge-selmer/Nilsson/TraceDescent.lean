module

public import Nilsson.TracePowers
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-! An operator is integral over any subfield containing the traces of its
powers. Project one monic relation coefficientwise, then kill the nilpotent
error. No descent of eigenvectors or finite generation of the original
correspondence algebra is needed. -/
@[expose] public section
noncomputable section
namespace Nilsson.TracePowers
open Module LinearMap Polynomial

variable {F k V : Type*} [Field F] [Field k] [CharZero k] [Algebra F k]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem nilpotent_of_moments (x y : End k V)
    (hy : y ∈ Algebra.adjoin k ({x} : Set (End k V)))
    (h : ∀ i : ℕ, trace k V (y * x^i) = 0) : IsNilpotent y := by
  apply nilpotent
  intro i
  rw [pow_succ']
  have ht : y ^ i ∈ (Algebra.adjoin k ({x} : Set (End k V))).toSubmodule :=
    Subalgebra.pow_mem _ hy i
  rw [Algebra.adjoin_eq_span,← Submonoid.powers_eq_closure] at ht
  generalize y ^ i = z at ht ⊢
  induction ht using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j,rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hz
    exact h _
  | zero => simp
  | add z t _ _ a b => rw [mul_add,map_add,a,b,add_zero]
  | smul a z _ h => rw [mul_smul_comm,map_smul,h,smul_zero]

omit [CharZero k] in
theorem retraction (F k : Type*) [Field F] [Field k] [Algebra F k] :
    ∃ f : k →ₗ[F] F, f 1 = 1 := by
  obtain ⟨f,h⟩ := (Algebra.linearMap F k).exists_leftInverse_of_injective
    (ker_eq_bot.mpr (algebraMap F k).injective)
  exact ⟨f,by simpa using DFunLike.congr_fun h 1⟩

omit [CharZero k] in
theorem projected_monic (f : k →ₗ[F] F) (hf : f 1 = 1) (p : k[X]) (hp : p.Monic) :
    (∑ i ∈ Finset.range (p.natDegree + 1), C (f (p.coeff i)) * X^i).Monic := by
  rw [Finset.sum_range_succ,hp.coeff_natDegree,hf,map_one,one_mul,add_comm]
  apply monic_X_pow_add
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 ?_)
  intro i hi
  exact (degree_C_mul_X_pow_le i _).trans_lt (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))

/-- All moments are in the indicated subfield. -/
def RationalPowers (F : Type*) [Field F] [Algebra F k] (x : End k V) : Prop :=
  ∀ i : ℕ, ∃ c : F, algebraMap F k c = trace k V (x^i)

omit [CharZero k] [FiniteDimensional k V] in
theorem projected_zero (f : k →ₗ[F] F) (x : End k V) (hr : RationalPowers F x)
    (p : k[X]) (h : aeval x p = 0) (j : ℕ) :
    trace k V ((∑ i ∈ Finset.range (p.natDegree + 1),
      algebraMap F k (f (p.coeff i)) • x^i) * x^j) = 0 := by
  have he := congrArg (fun z : End k V => algebraMap F k (f (trace k V (z * x^j)))) h
  rw [aeval_eq_sum_range] at he
  simp only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,← pow_add,
    zero_mul,map_zero] at he ⊢
  refine (Finset.sum_congr rfl fun i _ => ?_).trans he
  obtain ⟨c,hc⟩ := hr (i+j)
  rw [← hc,mul_comm (p.coeff i),← Algebra.smul_def c (p.coeff i),map_smul,smul_eq_mul,map_mul,mul_comm]

variable [Module F V] [IsScalarTower F k V]

theorem integral_of_rational_powers (x : End k V) (hr : RationalPowers F x) :
    IsIntegral F x := by
  obtain ⟨p,hp,h⟩ := LinearMap.exists_monic_and_aeval_eq_zero k x
  obtain ⟨f,hf⟩ := retraction F k
  let q : F[X] := ∑ i ∈ Finset.range (p.natDegree + 1), C (f (p.coeff i)) * X^i
  have he : aeval x q = ∑ i ∈ Finset.range (p.natDegree + 1),
      algebraMap F k (f (p.coeff i)) • x^i := by
    unfold q
    simp only [map_sum,map_mul,aeval_C,map_pow,aeval_X,← Algebra.smul_def,
      algebraMap_smul]
  have hy : aeval x q ∈ Algebra.adjoin k ({x} : Set (End k V)) := by
    rw [he]
    exact Subalgebra.sum_mem _ (fun i _ => Subalgebra.smul_mem _
      (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton k x) _) _)
  obtain ⟨n,hn⟩ := nilpotent_of_moments x (aeval x q) hy
    (by rw [he]; exact projected_zero f x hr p h)
  exact ⟨q^n,(projected_monic f hf p hp).pow _,by change aeval x (q^n) = 0; rw [map_pow,hn]⟩

end Nilsson.TracePowers
