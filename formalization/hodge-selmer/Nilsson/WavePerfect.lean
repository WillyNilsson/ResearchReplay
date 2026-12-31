module

public import Nilsson.WaveRays
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Primitive nondegeneracy and the symmetry needed when varying the
second operator. One polarization already fixes the transpose sign
of the original pairing on each bidegree. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wave
open Module LinearMap
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {X Y : Axis V} {ψ : Pairing V}

def GradedSign (X : Axis V) (G : ℤ → Submodule ℝ V) (ψ : Pairing V) : Prop :=
  ∀ m n : ℕ, ∀ x ∈ X.G m, x ∈ G n → ∀ y, ψ x y = (-1:ℝ)^(m+n) * ψ y x

lemma sign_square (m : ℕ) : (-1:ℝ)^m * (-1:ℝ)^m = 1 := by rw [← mul_pow]; simp

lemma coeff_pair (m i : ℕ) (hi : i ≤ m) : coeff m i * coeff m (m-i) = (-1:ℝ)^m := by
  have hn : (0:ℝ) < i.factorial := by exact_mod_cast i.factorial_pos
  have hk : (0:ℝ) < (m-i).factorial := by exact_mod_cast (m-i).factorial_pos
  unfold coeff
  rw [Nat.sub_sub_self hi,show (-1:ℝ)^m = (-1:ℝ)^i * (-1:ℝ)^(m-i) by
    rw [← pow_add,Nat.add_sub_of_le hi]]
  field_simp

theorem Rotation.twice (R : Rotation X) {m : ℕ} {x : V} (hx : x ∈ X.G m) :
    R.w (R.w x) = (-1:ℝ)^m • x := by
  refine X.stable_top.strings
    (fun k u => ∀ n : ℕ, k = n → R.w (R.w u) = (-1:ℝ)^n • u) (by simp)
    (fun k u v hu hv n e => by rw [map_add,map_add,hu n e,hv n e,smul_add])
    ?_ (Submodule.mem_top) hx m rfl
  intro k i hi u _ hu n e
  rw [R.rule k i hi u hu,map_smul,R.rule k (k-i) (by omega) u hu,
    Nat.sub_sub_self hi,smul_smul,coeff_pair k i hi]
  have h : (-1:ℝ)^k = (-1:ℝ)^n := by
    conv_lhs => rw [show k = n + (i+i) by omega,pow_add,pow_add,sign_square,mul_one]
  rw [h]

theorem Rotation.mirror (R : Rotation X) (h : Compatible X ψ) (x : V) :
    Compatible.Mirrors X ψ x (R.w x) := by
  refine X.strings (fun v => Compatible.Mirrors X ψ v (R.w v)) ?_ ?_ ?_ x
  · intro n j hj z hz; simp
  · intro u v hu hv n j hj z hz
    simp only [map_add,LinearMap.add_apply,hu n j hj z hz,hv n j hj z hz,mul_add]
  intro m i hi u hu
  rw [R.rule m i hi u hu]
  exact h.mirrors hi hu

theorem Rotation.isometry (R : Rotation X) (h : Compatible X ψ) (x y : V) :
    ψ (R.w x) (R.w y) = ψ x y := by
  refine X.strings (fun v => ψ (R.w x) (R.w v) = ψ x v) (by simp)
    (fun a b ha hb => by rw [map_add,map_add,ha,hb,map_add]) ?_ y
  intro m i hi u hu
  rw [R.rule m i hi u hu,map_smul,smul_eq_mul,R.mirror h x m (m-i) (by omega) u hu,
    Nat.sub_sub_self hi]
  have hn : (0:ℝ) < i.factorial := by exact_mod_cast i.factorial_pos
  have hk : (0:ℝ) < (m-i).factorial := by exact_mod_cast (m-i).factorial_pos
  conv_rhs => rw [← one_mul (ψ x ((X.E^i) u)),← sign_square i]
  unfold coeff
  field_simp

namespace Along
variable (h : Along X Y) (g : Along Y X)
include h g

theorem graded_sign [FiniteDimensional ℝ V] (hx : Compatible X ψ) (hy : Compatible Y ψ)
    (hs : Separates ψ) (hp : Polarized X Y ψ) : GradedSign X Y.G ψ := by
  obtain ⟨R⟩ := hx.rotation hs
  obtain ⟨S⟩ := hy.rotation hs
  intro m n x hm hn y
  have e := (h.positive R S g hx hy hp).sym (R.w (S.w x)) trivial y trivial
  change ψ (R.w (S.w x)) (R.w (S.w y)) = ψ y (R.w (S.w (R.w (S.w x)))) at e
  rw [R.isometry hx,S.isometry hy,← h.rot_rot g,R.twice (m := m) (g.across S _ _ (g.across S _ _ hm)),
    S.twice hn,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← pow_add] at e
  exact e

theorem primitive_dual (hx : Compatible X ψ) (hy : Compatible Y ψ)
    (hs : Separates ψ) (m n : ℕ) :
    TestsAll (twist X Y ψ m n) (X.prim m ⊓ Y.prim n) (X.prim m ⊓ Y.prim n) := by
  intro x hx' hz
  apply hs
  refine h.strings g (fun y => ψ x y = 0) (map_zero _)
    (fun u v hu hv => by rw [map_add,hu,hv,add_zero]) ?_
  intro a i b j hi hj u hu hv
  by_cases e : m = a ∧ i = m
  · by_cases f : n = b ∧ j = n
    · obtain ⟨rfl,rfl⟩ := e
      obtain ⟨rfl,rfl⟩ := f
      exact hz u ⟨hu,hv⟩
    rw [h.exchange]
    simpa using hy.off hx'.2 ((h.prim_stable g b).down_pow hv i) 0 j (by omega)
  simpa using hx.off hx'.1 ((g.prim_stable h a).down_pow hu j) 0 i (by omega)

omit g in
theorem twist_symm (hx : Compatible X ψ) (hy : Compatible Y ψ)
    (sg : GradedSign X Y.G ψ) (m n : ℕ)
    (x : V) (hm : x ∈ X.G m) (hn : x ∈ Y.G n) (y : V) :
    twist X Y ψ m n x y = twist X Y ψ m n y x := by
  change ψ x ((X.E^m) ((Y.E^n) y)) = ψ y ((X.E^m) ((Y.E^n) x))
  have em : ψ ((X.E^m) ((Y.E^n) y)) x = (-1:ℝ)^m * ψ ((Y.E^n) y) ((X.E^m) x) :=
    by simpa using hx.move ((Y.E^n) y) x m 0
  have en : ψ ((Y.E^n) y) ((X.E^m) x) = (-1:ℝ)^n * ψ y ((Y.E^n) ((X.E^m) x)) :=
    by simpa using hy.move y ((X.E^m) x) n 0
  rw [sg m n x hm hn,em,en,← h.exchange m n x,← mul_assoc ((-1:ℝ)^m),
    ← pow_add,← mul_assoc,sign_square,one_mul]

end Along
end Nilsson.Wave
