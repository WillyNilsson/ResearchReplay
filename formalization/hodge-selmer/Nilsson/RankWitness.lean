module

public import Nilsson.RankTests
public import Nilsson.RankModel

/-! The wall of Proposition constant, with the whole grade-r defect
and the actual realization multiple in the rational parameter. -/
@[expose] public section
noncomputable section
namespace Nilsson.CycleRank.Strings
open Module LinearMap Wall

universe w
variable {K E W R Z : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    [Module ℚ E] [IsScalarTower ℚ K E] [FiniteDimensional K E]
    [AddCommGroup W] [Module K W] [Module ℚ W] [IsScalarTower ℚ K W]
    [FiniteDimensional K W] [CommRing R] [Algebra K R] [Nontrivial R]
    {r d : ℕ} {S : Strings K E (r+1)} {A : Subalgebra ℚ (End K E)}
    (T : S.Slots A W d) (hL : S.L ∈ A) (h : S.Prior A)
    {P : Pairing K (S.root r)} (D : S.Product A r P R Z)
    (C : Cup (S.square A hL r (by omega) (S.prior_rest A hL h r le_rfl) D) r)

theorem Slots.witness (ht : T.Traces) (ha : S.Transposes A r P)
    (hp : 0 < S.s A hL) (φ : RealAlg →ₐ[ℚ] K)
    {family : Cup.Family.{w} C} (realize : C.Realizable family) :
    ∃ (α x : R) (a : Primitive C.H x α (2*(r+1-r)) r) (B : Cover.{w} a C.tr),
      family α x a B ∧ α ≠ 0 ∧ α ∈ D.algebraic ∧ (∀ z, D.intersection z α = 0) ∧
      (∀ j, 0 < j → ∀ z, D.intersection z (B.data.char.c j) = 0) ∧
      (∀ j, 0 < j → B.data.char.c j =
        if j = r+2 then (B.data.N:K) • α else 0) ∧
      ∃ t : RealAlg, 0 < (t:ℝ) ∧
        t^(2*(2+r)) = (Rat.cast (radicand (B.l+2) 2 r C.volume
          ((B.data.N:ℚ)^2 * (S.s A hL : ℚ)/2)) : RealAlg) ∧
        ∃ y ∈ B.grade.low, y ≠ 0 ∧ (B.data.bundle a C.tr).op (φ t)^(B.l+2) * y = 0 := by
  let J := S.action A hL r (by omega)
  let R' := S.square A hL r (by omega) (S.prior_rest A hL h r le_rfl) D
  have tr := T.rational hL ht
  have ht' : Traced J := (S.compression A hL h).traced tr
  have hn : (1 : End K (S.root r)) ∉ J := by
    intro he
    exact hp.ne' ((S.constant A hL h tr).symm.trans ((zero_iff ht').mpr he))
  obtain ⟨α,x,hne,hal,hz,hH,hm,he,hs,hq⟩ :=
    R'.bad ht' (S.adjoint A hL (by omega) (S.prior_rest A hL h r le_rfl) ha) hn C.sign_sq
  change (S.square A hL r (by omega) (S.prior_rest A hL h r le_rfl) D).H α = 0 at hH
  change ((S.square A hL r (by omega) (S.prior_rest A hL h r le_rfl) D).H^(2*(r+1-r))) x = α at he
  rw [C.act] at hH
  rw [C.power] at he
  have a : Primitive C.H x α (2*(r+1-r)) r :=
    ⟨C.hr,Nat.mul_pos (by decide) C.hd,he,hH⟩
  obtain ⟨B,hB⟩ := realize α x hne hal hz hm a
  refine ⟨α,x,a,B,hB,hne,hal,hz,C.numerical a B hz,?_,?_⟩
  · intro j hj
    rw [B.data.single j hj a,show r+2*(r+1-r) = r+2 by omega]
  have hp' : 0 < Cup.mass J (r+1-r) B.data.N :=
    mul_pos (pow_pos (Nat.cast_pos.mpr B.data.positive) _) hq
  have hv : (B.data.bundle a C.tr).V = (C.volume : K) := C.integral
  obtain ⟨t,ht0,hq',hv',hn',hf,_⟩ :=
    wall B.grade C.pos hp' hv (C.scaled_square a B hs) φ
  have h2 : 2*(r+1-r) = 2 := by omega
  refine ⟨t,ht0,?_,_,hv',hn',?_⟩
  · have hm' : Cup.mass J (r+1-r) B.data.N =
        (B.data.N:ℚ)^2 * (S.s A hL : ℚ) / 2 := S.mass A hL h tr _
    rw [hm'] at hq'
    simpa only [h2] using hq'
  rw [show B.l+2 = B.l+2*(r+1-r) by omega]
  exact hf

end Nilsson.CycleRank.Strings
