module

public import Nilsson.WallChern
public import Nilsson.WallLefschetz

/-! From a Chern character difference to the specialized projective relation. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wall
open Finset

variable {K R A : Type*} [Field K] [CharZero K] [CommRing R] [CommRing A]
    [Algebra K R] [Algebra K A] {l k r : ℕ} {H x α : R}

theorem concentrated_relation {β : R} {p : ℕ} (C : Chern K R H β p)
    (hp : 0 < p) (hpl : p ≤ l+1) (h : H*β = 0) (hβ : β*β = 0)
    (pull : R →ₐ[K] A) (ξ : A)
    (rel : ∑ i ∈ range (l+1+1), pull (C.c i) * ξ^(l+1-i) = 0) :
    ξ^(l+1) = -(pull β * ξ^(l+1-p)) := by
  rw [sum_range_succ',C.unit,map_one,one_mul,Nat.sub_zero,
    sum_eq_single_of_mem (p-1) (mem_range.mpr (by omega))] at rel
  · rw [Nat.sub_add_cancel hp,C.single hp h hβ p hp,ite_eq_left rfl] at rel
    exact eq_neg_of_add_eq_zero_right rel
  intro i _ hi
  rw [C.single hp h hβ _ (Nat.succ_pos _),ite_eq_right (by omega),map_zero,zero_mul]

/-- Ordinary bundle and Chern character inputs before isolating the sole
positive Chern class. The integer N comes from clearing denominators. -/
structure Realization (K R A : Type*) [Field K] [CommRing R] [CommRing A]
    [Algebra K R] [Algebra K A] (l k r : ℕ) (H α : R) where
  N : ℕ
  positive : 0 < N
  rank : r+k ≤ l+1
  ξ : A
  pull : R →ₐ[K] A
  push : A →ₗ[K] R
  char : Chern K R H ((N:K) • α) (r+k)
  relation : ∑ i ∈ range (l+1+1), pull (char.c i) * ξ^(l+1-i) = 0
  projection : ∀ a z, push (pull a * z) = a * push z
  below : ∀ j < l, push (ξ^j) = 0
  at_top : push (ξ^l) = 1

structure Primitive (H x α : R) (k r : ℕ) : Prop where
  hr : 0 < r
  hk : 0 < k
  raise : H^k * x = α
  kill : H * α = 0

namespace Primitive
variable (h : Primitive H x α k r)
include h in
omit [CharZero K] in
theorem scaled (a : K) :
    H^k * (a • x) = a • α ∧ H * (a • α) = 0 ∧ (a • α) * (a • α) = 0 := by
  have he : α * α = 0 := by
    have hh : H^k * α = 0 := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero h.hk.ne'
      rw [hj,pow_succ,mul_assoc,h.kill,mul_zero]
    calc α * α = H^k * x * α := by rw [h.raise]
         _ = 0 := by rw [mul_right_comm,hh,zero_mul]
  simp [h.raise,h.kill,he]
end Primitive

namespace Realization
variable (D : Realization K R A l k r H α) (h : Primitive H x α k r)
  (tr : R →ₗ[K] K)

def bundle : Bundle K R A l k r where
  hr := h.hr
  hk := h.hk
  rank := D.rank
  H := H
  x := (D.N:K) • x
  γ := (D.N:K) • α
  ξ := D.ξ
  pull := D.pull
  push := D.push
  tr := tr
  raise := (h.scaled (D.N:K)).1
  primitive := (h.scaled (D.N:K)).2.1
  relation := concentrated_relation D.char (Nat.add_pos_left h.hr k) D.rank
    (h.scaled (D.N:K)).2.1 (h.scaled (D.N:K)).2.2 D.pull D.ξ D.relation
  projection := D.projection
  below := D.below
  at_top := D.at_top

theorem single (i : ℕ) (hi : 0 < i) (a : Primitive H x α k r) :
    D.char.c i = if i = r+k then (D.N:K) • α else 0 :=
  D.char.single (Nat.add_pos_left a.hr k) (a.scaled (D.N:K)).2.1 (a.scaled (D.N:K)).2.2 i hi

theorem square : (D.bundle h tr).S = (D.N:K)^2 * tr (x*α) := by
  change tr (((D.N:K) • x) * ((D.N:K) • α)) = _
  rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul,sq,mul_assoc]

end Realization
end Nilsson.Wall
