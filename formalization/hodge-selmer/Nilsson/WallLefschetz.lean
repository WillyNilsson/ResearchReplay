module

public import Nilsson.WallWitness
public import Nilsson.WallParameter

/-! Explicit rank loss on the projective bundle. The hypotheses here describe
the projective bundle expansion, gradedness and Poincaré duality. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wall
open Finset

variable {K R A : Type*} [Field K] [CharZero K] [CommRing R] [CommRing A]
    [Algebra K R] [Algebra K A] {l k r : ℕ} (B : Bundle K R A l k r)

structure Grading (B : Bundle K R A l k r) where
  low : Submodule K A
  high : Submodule K A
  coeffs : Fin (r+1) → Submodule K R
  base_zero : ∀ z ∈ coeffs (Fin.last r), ∃ c : K, z = algebraMap K R c
  pull_mem : B.pull B.x ∈ low
  vector_mem : ∀ a, B.vector a ∈ low
  expansion : ∀ y ∈ low, ∃ f : Fin (r+1) → R, (∀ a, f a ∈ coeffs a) ∧
    y = ∑ a, B.test a.val (f a)
  graded : ∀ t y, y ∈ low → B.op t^(l+k) * y ∈ high
  duality : ∀ y ∈ high, (∀ z ∈ low, B.degree (y*z) = 0) → y = 0

variable {B} (G : Grading B)

namespace Grading

omit [CharZero K] in
theorem witness_mem (t : K) : B.witness t ∈ G.low :=
  G.low.add_mem G.pull_mem (G.low.sum_mem fun a _ => G.low.smul_mem _ (G.vector_mem a))

include G in
theorem in_kernel {t : K} (hv : B.V ≠ 0) (ht : t ≠ 0) (he : B.Equation t) :
    B.op t^(l+k) * B.witness t = 0 := by
  apply G.duality _ (G.graded t _ (G.witness_mem t))
  intro z hz
  obtain ⟨f,hf,rfl⟩ := G.expansion z hz
  rw [mul_sum,map_sum]
  apply sum_eq_zero
  intro b _
  rw [mul_right_comm]
  apply B.annihilates hv ht he b (f b)
  intro e
  subst b
  exact G.base_zero _ (hf _)

theorem not_injective [Nontrivial R] {t : K} (hv : B.V ≠ 0) (ht : t ≠ 0)
    (he : B.Equation t) :
    ¬ Set.InjOn (fun y => B.op t^(l+k) * y) (G.low : Set A) := by
  intro h
  exact B.witness_ne hv ht he (h (G.witness_mem t) G.low.zero_mem
    ((G.in_kernel hv ht he).trans (mul_zero _).symm))

end Grading

/-- Proposition wall. The parameter is chosen as a positive real algebraic
number and the kernel statement holds in the chosen coefficient field. -/
theorem wall [Nontrivial R] {V μ : ℚ} (hV : 0 < V) (hμ : 0 < μ)
    (v : B.V = (V:K)) (s : B.S = (-1:K)^r * μ) (φ : RealAlg →ₐ[ℚ] K) :
    ∃ t : RealAlg, 0 < (t : ℝ) ∧
      t^(2*(k+r)) = (radicand (l+k) k r V μ : RealAlg) ∧
      B.witness (φ t) ∈ G.low ∧ B.witness (φ t) ≠ 0 ∧
      B.op (φ t)^(l+k) * B.witness (φ t) = 0 ∧
      ¬ Set.InjOn (fun y => B.op (φ t)^(l+k) * y) (G.low : Set A) := by
  have hr := B.hr
  have hl := B.le
  obtain ⟨t,ht,he,h0,hq⟩ := parameter (l+k) k r (by omega) (by omega) hV hμ φ
  have h : B.Equation (φ t) := by rw [Bundle.Equation,v,s]; exact hq
  have hv : B.V ≠ 0 := by rw [v]; exact_mod_cast hV.ne'
  exact ⟨t,ht,he,G.witness_mem _,B.witness_ne hv h0 h,G.in_kernel hv h0 h,
    G.not_injective hv h0 h⟩

end Nilsson.Wall
