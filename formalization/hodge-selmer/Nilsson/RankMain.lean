module

public import Nilsson.RankModel

/-! The first missing inverse and the restricted projective-bundle criterion,
conditional on ordinary realization data in each degree. -/
@[expose] public section
noncomputable section
namespace Nilsson.CycleRank.Strings
open Module LinearMap Wall

universe w
variable {K E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    [Module ℚ E] [IsScalarTower ℚ K E] [FiniteDimensional K E]
    {n : ℕ} (S : Strings K E n) (A : Subalgebra ℚ (End K E)) (hL : S.L ∈ A)
    (R : Type*) [CommRing R] [Algebra K R] (Z : ℕ → Type*)

include hL in
/-- At the first missing degree, every compatible realization of the
square has an algebraic numerical null class with the exact nonzero pairing. -/
theorem first_obstruction (ht : S.RationalTrace A) (hn : ¬ S.B A) :
    ∃ (i : ℕ) (hi : i < n), S.rest i ∈ A ∧
      (1 : End K (S.root i)) ∉ S.action A hL i hi.le ∧
      (∀ j < i, ∀ hj : j < n, S.rest j ∈ A →
        (1 : End K (S.root j)) ∈ S.action A hL j hj.le) ∧
      ∀ (P : Pairing K (S.root i)), P.σ = (-1:K)^i → S.Transposes A i P →
      ∀ D : S.Product A i P R (Z i),
        ∃ (α x : R) (s : ℕ), α ≠ 0 ∧ α ∈ D.algebraic ∧ (∀ z, D.intersection z α = 0) ∧
          (D.L + D.right) α = 0 ∧ x ∈ D.piece ∧
          ((D.L + D.right)^(2*(n-i))) x = α ∧
          (-1:K)^i * D.degree x α = (s:K) / ((2*(n-i)).choose (n-i) : K) ∧
          0 < (s:ℚ) / ((2*(n-i)).choose (n-i) : ℚ) := by
  rw [S.algebraic_iff A hL,Steps] at hn
  push Not at hn
  classical
  let i := Nat.find hn
  obtain ⟨hi,hr,hmiss⟩ := Nat.find_spec hn
  refine ⟨i,hi,hr,hmiss,?_,?_⟩
  · intro j hj hlt hr'
    by_contra hm
    exact Nat.find_min hn hj ⟨hlt,hr',hm⟩
  intro P hs ha D
  have hh : P.σ * P.σ = 1 := by rw [hs,← mul_pow,neg_one_mul,neg_neg,one_pow]
  obtain ⟨α,x,hne,hal,hz,he,hx,hl,hq,hp⟩ :=
    (S.square A hL i hi.le hr D).bad (S.primitive_trace A hL hi.le hr ht)
      (S.adjoint A hL hi.le hr ha) hmiss hh
  exact ⟨α,x,defect (S.action A hL i hi.le),hne,hal,hz,he,hx,hl,hs ▸ hq,hp⟩

/-- At zero we need only numerical detection on algebraic top classes.
At positive degrees only the bundles coming from realization of null
classes, and only the positive radicals of rational numbers, are tested. -/
def Restricted (φ : RealAlg →ₐ[ℚ] K) : Prop :=
  ∀ i, ∀ hi : i < n, ∀ hr : S.rest i ∈ A,
    ∃ P : Pairing K (S.root i), P.σ = (-1:K)^i ∧ S.Transposes A i P ∧
    ∃ D : S.Product A i P R (Z i),
      (i = 0 → ∀ α ∈ D.algebraic, (∀ z, D.intersection z α = 0) → α = 0) ∧
      (0 < i → ∃ C : Cup (S.square A hL i hi.le hr D) i,
        ∃ family : Cup.Family.{w} C, C.Realizable family ∧ C.Tests family φ)

/-- Algebraic implication (iii) → (i) of Theorem main in ranks.tex. -/
theorem restricted_implies_B [Nontrivial R] (ht : S.RationalTrace A)
    (φ : RealAlg →ₐ[ℚ] K) (test : Restricted.{w} S A hL R Z φ) : S.B A := by
  apply S.algebraic A hL
  intro i hi hr
  obtain ⟨P,hs,ha,D,h0,htest⟩ := test i hi hr
  have ht' := S.primitive_trace A hL hi.le hr ht
  have ha' := S.adjoint A hL hi.le hr ha
  rcases Nat.eq_zero_or_pos i with e|h
  · by_contra hn
    have hh : P.σ * P.σ = 1 := by rw [hs,← mul_pow,neg_one_mul,neg_neg,one_pow]
    obtain ⟨α,_,hne,hal,hz,_⟩ := (S.square A hL i hi.le hr D).bad ht' ha' hn hh
    exact hne (h0 e α hal hz)
  obtain ⟨C,family,realize,hC⟩ := htest h
  exact C.recover ht' ha' φ realize hC

end Nilsson.CycleRank.Strings
