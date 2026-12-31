module

public import Nilsson.WaveAxis
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Construction of the Weyl element from hard Lefschetz and the original
pairing. The formula on primitive strings determines a linear map because
its pairing with every string is given by a linear functional. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wave
open Module LinearMap
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def coeff (m i : ℕ) : ℝ := (-1:ℝ)^i * i.factorial / (m-i).factorial

theorem coeff_ne (m i : ℕ) : coeff m i ≠ 0 := by
  have h : (0:ℝ) < i.factorial := by exact_mod_cast i.factorial_pos
  have h' : (0:ℝ) < (m-i).factorial := by exact_mod_cast (m-i).factorial_pos
  unfold coeff
  positivity

theorem coeff_sign (m i : ℕ) : 0 < coeff m i * (-1:ℝ)^i := by
  have h : (0:ℝ) < i.factorial := by exact_mod_cast i.factorial_pos
  have h' : (0:ℝ) < (m-i).factorial := by exact_mod_cast (m-i).factorial_pos
  have e : (-1:ℝ)^i * (-1:ℝ)^i = 1 := by rw [← mul_pow]; simp
  unfold coeff
  rw [div_mul_eq_mul_div, mul_right_comm, e, one_mul]
  exact div_pos h h'

structure Compatible (X : Axis V) (ψ : Pairing V) : Prop where
  skew : ∀ x y, ψ (X.E x) y = -ψ x (X.E y)
  orth : ∀ a b, a+b ≠ 0 → ∀ x ∈ X.G a, ∀ y ∈ X.G b, ψ x y = 0

def Separates (ψ : Pairing V) := ∀ x, (∀ y, ψ x y = 0) → x = 0

structure Rotation (X : Axis V) where
  w : V ≃ₗ[ℝ] V
  rule : ∀ (m i : ℕ), i ≤ m → ∀ x ∈ X.prim m,
    w ((X.E^i) x) = coeff m i • (X.E^(m-i)) x

variable {X : Axis V} {ψ : Pairing V}

namespace Compatible
variable (h : Compatible X ψ)
include h

theorem move (x y : V) (i j : ℕ) :
    ψ ((X.E^i) x) ((X.E^j) y) = (-1:ℝ)^i * ψ x ((X.E^(i+j)) y) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rw [step_pow, h.skew, ← step_pow, ih, show i.succ+j = i+(j+1) by omega, pow_succ]
    ring

theorem move' (x y : V) (i j : ℕ) :
    ψ ((X.E^i) x) ((X.E^j) y) = (-1:ℝ)^j * ψ ((X.E^(i+j)) x) y := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rw [step_pow, show ψ ((X.E^i) x) (X.E ((X.E^j) y)) =
      -ψ (X.E ((X.E^i) x)) ((X.E^j) y) by rw [h.skew, neg_neg],
      ← step_pow, ih, show i+j.succ = i+1+j by omega, pow_succ]
    ring

theorem off {m n : ℕ} {x y : V} (hx : x ∈ X.prim m) (hy : y ∈ X.prim n)
    (i j : ℕ) (hne : ¬ (m = n ∧ i+j = m)) :
    ψ ((X.E^i) x) ((X.E^j) y) = 0 := by
  by_cases hm : m+1 ≤ i+j
  · rw [h.move', past _ (mem_ker.mp hx.2) hm, map_zero, LinearMap.zero_apply, mul_zero]
  by_cases hn : n+1 ≤ i+j
  · rw [h.move, past _ (mem_ker.mp hy.2) hn, map_zero, mul_zero]
  exact h.orth _ _ (by omega) _ (X.grade_pow hx.1 i) _ (X.grade_pow hy.1 j)

omit h in
def Mirrors (X : Axis V) (ψ : Pairing V) (x y : V) :=
  ∀ n j : ℕ, j ≤ n → ∀ z ∈ X.prim n,
    ψ y ((X.E^j) z) = ((j.factorial:ℝ) / (n-j).factorial * (-1)^(n-j)) *
      ψ x ((X.E^(n-j)) z)

theorem mirrors {m i : ℕ} (hi : i ≤ m) {x : V} (hx : x ∈ X.prim m) :
    Mirrors X ψ ((X.E^i) x) (coeff m i • (X.E^(m-i)) x) := by
  intro n j hj z hz
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  by_cases he : m = n ∧ i = j
  · obtain ⟨rfl,rfl⟩ := he
    rw [h.move,h.move,Nat.sub_add_cancel hi,Nat.add_sub_of_le hi]
    unfold coeff
    ring
  rw [h.off hx hz _ _ (by omega), h.off hx hz _ _ (by omega), mul_zero, mul_zero]

theorem mirrors_exists (x : V) : ∃ y, Mirrors X ψ x y := by
  refine X.strings (fun u => ∃ v, Mirrors X ψ u v) ?_ ?_ ?_ x
  · exact ⟨0, by intro n j hj z hz; simp⟩
  · rintro a b ⟨u,hu⟩ ⟨v,hv⟩
    refine ⟨u+v,fun n j hj z hz => ?_⟩
    simp only [map_add, LinearMap.add_apply, hu n j hj z hz, hv n j hj z hz, mul_add]
  · exact fun _ _ hi _ hx => ⟨_,h.mirrors hi hx⟩

omit h in
theorem mirrors_unique (hs : Separates ψ) {x y z : V}
    (hy : Mirrors X ψ x y) (hz : Mirrors X ψ x z) : y = z := by
  apply sub_eq_zero.mp
  apply hs
  refine X.strings (fun u => ψ (y-z) u = 0) (map_zero _) ?_ ?_
  · intro a b ha hb
    rw [map_add,ha,hb,add_zero]
  · intro n j hj v hv
    rw [map_sub, LinearMap.sub_apply, hy n j hj v hv, hz n j hj v hv, sub_self]

theorem rotation [FiniteDimensional ℝ V] (hs : Separates ψ) : Nonempty (Rotation X) := by
  choose w hw using h.mirrors_exists
  let L : End ℝ V := {
    toFun := w
    map_add' := by
      intro x y
      apply mirrors_unique hs (hw (x+y))
      intro n j hj v hv
      simp only [map_add, LinearMap.add_apply, hw x n j hj v hv, hw y n j hj v hv, mul_add]
    map_smul' := by
      intro r x
      apply mirrors_unique hs (hw (r • x))
      intro n j hj v hv
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hw x n j hj v hv,
        RingHom.id_apply]
      ring }
  have rule (m i : ℕ) (hi : i ≤ m) (x : V) (hx : x ∈ X.prim m) :
      L ((X.E^i) x) = coeff m i • (X.E^(m-i)) x :=
    mirrors_unique hs (hw _) (h.mirrors hi hx)
  have onto : Function.Surjective L := by
    intro x
    refine X.strings (fun x => x ∈ LinearMap.range L) (zero_mem _) (fun _ _ => add_mem) ?_ x
    intro m i hi u hu
    have hh := LinearMap.mem_range_self L ((X.E^(m-i)) u)
    rw [rule _ _ (by omega) _ hu,Nat.sub_sub_self hi] at hh
    exact (Submodule.smul_mem_iff _ (coeff_ne m (m-i))).mp hh
  exact ⟨⟨LinearEquiv.ofBijective L ⟨LinearMap.injective_iff_surjective.mpr onto,onto⟩, rule⟩⟩

end Compatible
end Nilsson.Wave

