module

public import Nilsson.RankConstant

/-! The inverse-transfer part of Lemma spread in the ordinary string model. -/
@[expose] public section
noncomputable section
namespace Nilsson.CycleRank.Strings
open Module LinearMap

variable {K E Y : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    [Module ℚ E] [IsScalarTower ℚ K E] [AddCommGroup Y] [Module K Y]
    {r : ℕ} (S : Strings K E (r+1)) (A : Subalgebra ℚ (End K E))

/-- The pullback of a lower-degree correspondence to a section, after
localization on the incidence variety. Here Y is total cohomology. -/
structure Restriction (i d : ℕ) (j : E →ₗ[K] Y) (push : Y →ₗ[K] E) (L : End K Y) where
  inj : Set.InjOn j (S.grade i : Set E)
  projection : ∀ x, push (j x) = (d:K) • S.L x
  intertwine : ∀ x, L (j x) = j (S.L x)
  z : End K E
  alg : z ∈ A
  deg : S.Lowers z (r+1-i)
  pull : ∀ x ∈ S.grade i, j (z (push ((L^(r-i)) (j x)))) = j x

variable {i d : ℕ} {j : E →ₗ[K] Y} {push : Y →ₗ[K] E} {L : End K Y}
    (T : S.Restriction A i d j push L)

include T in
theorem pull_power (a : ℕ) (x : E) : (L^a) (j x) = j ((S.L^a) x) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih,T.intertwine]

theorem spread_lowers : S.Lowers ((d:ℚ) • T.z) (r+1-i) := by
  intro m hm a ha k hk b hb e x
  rw [LinearMap.smul_apply,LinearMap.map_smul_of_tower,
    T.deg _ hm _ ha _ hk _ hb e,smul_zero]

theorem spread_left (hi : i < r) (x : E) (hx : x ∈ S.grade i) :
    ((d:ℚ) • T.z) ((S.L^(r+1-i)) x) = x := by
  have hh := ((S.inverts i (by omega)).1 _ hx).1
  rw [show 2*(r+1)-i = i+2*(r+1-i) by omega] at hh
  refine T.inj (S.lower_act (S.spread_lowers A T) hh) hx ?_
  have he := T.pull x hx
  rw [S.pull_power A T,T.projection,map_smul] at he
  rw [LinearMap.smul_apply,show r+1-i = (r-i)+1 by omega,pow_succ',mul_apply_eq_comp]
  simpa only [Nat.cast_smul_eq_nsmul] using he

theorem spread_inverse (hi : i < r) : S.Inverts i ((d:ℚ) • T.z) := by
  have hi' : i ≤ r+1 := by omega
  constructor
  · intro x hx
    exact ⟨((S.inverts i hi').1 x hx).1,S.spread_left A T hi x hx⟩
  intro x hx
  obtain ⟨hu,he⟩ := (S.inverts i hi').2 x hx
  have ht := S.spread_left A T hi _ hu
  rw [he] at ht
  rw [ht]
  exact ⟨hu,he⟩

theorem spread (d : ℕ) (j : E →ₗ[K] Y) (push : Y →ₗ[K] E) (L : End K Y)
    (data : ∀ i < r, Nonempty (S.Restriction A i d j push L)) : S.Prior A := by
  intro i hi
  obtain ⟨T⟩ := data i hi
  exact ⟨_,A.smul_mem T.alg (d:ℚ),S.spread_lowers A T,S.spread_inverse A T hi⟩

end Nilsson.CycleRank.Strings
