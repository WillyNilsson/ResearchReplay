module

public import Nilsson.RankBridge

/-! A missing inverse forces a concrete failure at a positive algebraic root.
The geometric realization is only needed for numerically trivial classes. -/
@[expose] public section
noncomputable section
namespace Nilsson.CycleRank.Cup
open Module LinearMap Wall

universe w
variable {F K V R Z : Type*} [Field F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module F V] [IsScalarTower F K V]
  [CommRing R] [Algebra K R] [Nontrivial R]
  {J : Actions F K V} {P : Pairing K V} {d r : ℕ} {S : Square J P R Z d}
  (C : Cup S r)

/-- The caller chooses which projective bundles actually occur in the
geometric theory. Arbitrary abstract models need never be tested. -/
abbrev Family := ∀ α x, ∀ h : Primitive C.H x α (2*d) r, Cover.{w} h C.tr → Prop

def Realizable (family : Family.{w} C) : Prop :=
  ∀ α x, α ≠ 0 → α ∈ S.algebraic → (∀ z, S.intersection z α = 0) →
    x ∈ S.piece → ∀ h : Primitive C.H x α (2*d) r, ∃ D, family α x h D

def Tests (family : Family.{w} C) (φ : RealAlg →ₐ[ℚ] K) : Prop :=
  ∀ (α x : R) (h : Primitive C.H x α (2*d) r) (D : Cover.{w} h C.tr), family α x h D →
    (∀ i, 0 < i → ∀ z, S.intersection z (D.data.char.c i) = 0) →
    (∀ i, 0 < i → i ≠ r+2*d → D.data.char.c i = 0) →
    ∀ q : ℚ, 0 < q → ∀ t : RealAlg, 0 < (t : ℝ) → t^(2*(2*d+r)) = (q : RealAlg) →
      Set.InjOn (fun y => (D.data.bundle h C.tr).op (φ t)^(D.l+2*d) * y)
        (D.grade.low : Set D.A)

/-- Even the restricted tests in (iii) force the missing identity on this
primitive degree. The exponent is 2(2n-i) with r=i and d=n-i. -/
theorem recover (ht : Traced J) (ha : StableAdjoint P J) (φ : RealAlg →ₐ[ℚ] K)
    {family : Family.{w} C} (realize : C.Realizable family) (test : C.Tests family φ) : (1 : End K V) ∈ J := by
  by_contra hn
  obtain ⟨α,x,hne,hal,hz,hH,hm,he,hs,hq⟩ := S.bad ht ha hn C.sign_sq
  rw [C.act] at hH
  rw [C.power] at he
  have h : Primitive C.H x α (2*d) r := ⟨C.hr,Nat.mul_pos (by decide) C.hd,he,hH⟩
  obtain ⟨D,hD⟩ := realize α x hne hal hz hm h
  have hp : 0 < mass J d D.data.N :=
    mul_pos (pow_pos (Nat.cast_pos.mpr D.data.positive) _) hq
  have hv : (D.data.bundle h C.tr).V = (C.volume : K) := C.integral
  obtain ⟨t,ht',htq,_,_,_,hf⟩ := wall D.grade C.pos hp hv (C.scaled_square h D hs) φ
  apply hf
  have hl := (D.data.bundle h C.tr).le
  apply test α x h D hD (C.numerical h D hz) _ _
    (parameter_pos (D.l+2*d) (2*d) r (by omega) C.pos hp) t ht' htq
  intro i hi hi'
  rw [D.data.single i hi h,ite_eq_right hi']

end Nilsson.CycleRank.Cup
