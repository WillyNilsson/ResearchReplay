module

public import Nilsson.WavePositive
import Mathlib.Tactic.Ring

/-! The double Weyl rotation makes the primitive positivity hypothesis
into an inner product. The coefficients and all orthogonality assertions
are deduced on strings rather than assumed. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wave
open Module LinearMap
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Twisted forms in the joint primitive positivity hypothesis. -/
def twist (X Y : Axis V) (ψ : Pairing V) (m n : ℕ) : Pairing V :=
  ψ.compl₂ (X.E^m * Y.E^n)

def Polarized (X Y : Axis V) (ψ : Pairing V) : Prop :=
  ∀ m n, Positive (twist X Y ψ m n) (X.prim m ⊓ Y.prim n)

structure Block where
  m : ℕ
  i : ℕ
  n : ℕ
  j : ℕ
  hi : i ≤ m
  hj : j ≤ n

def Block.part (X Y : Axis V) (b : Block) : Submodule ℝ V :=
  (X.prim b.m ⊓ Y.prim b.n).map (X.E^b.i * Y.E^b.j)

variable {X Y : Axis V} (R : Rotation X) (S : Rotation Y) {ψ : Pairing V}

def metric (ψ : Pairing V) : Pairing V := ψ.compl₂ (R.w.toLinearMap ∘ₗ S.w.toLinearMap)

theorem adjoint {D : End ℝ V} (hd : ∀ x y, ψ (D x) y = -ψ x (D y)) (x y : V) :
    metric R S ψ (D x) y = metric R S ψ x (adj R S D y) := by
  change ψ (D x) (R.w (S.w y)) = ψ x (R.w (S.w (adj R S D y)))
  rw [hd, adj, LinearMap.neg_apply, map_neg, map_neg, map_neg, S.turn_conj, R.turn_conj]

namespace Along
variable (h : Along X Y) (g : Along Y X)
include h g

theorem turn_both (b : Block) {y : V} (hy : y ∈ X.prim b.m ⊓ Y.prim b.n) :
    R.w (S.w ((X.E^b.i) ((Y.E^b.j) y))) =
      coeff b.n b.j • coeff b.m b.i • (X.E^(b.m-b.i)) ((Y.E^(b.n-b.j)) y) := by
  rw [← h.rot_pow S, S.rule b.n b.j b.hj _ hy.2, map_smul, map_smul,
    R.rule b.m b.i b.hi _ ((g.prim_stable h _).down_pow hy.1 _)]

omit g in
theorem exchange (i j : ℕ) (u : V) :
    (X.E^i) ((Y.E^j) u) = (Y.E^j) ((X.E^i) u) :=
  DFunLike.congr_fun ((h.commute.pow_left i).pow_right j).eq u

theorem parts : ⨆ b : Block, b.part X Y = ⊤ := by
  apply top_unique
  intro x _
  refine h.strings g (fun z => z ∈ ⨆ b : Block, b.part X Y)
    (zero_mem _) (fun _ _ => add_mem) ?_ x
  intro m i n j hi hj u hu hv
  exact Submodule.mem_iSup_of_mem (⟨m,i,n,j,hi,hj⟩ : Block) ⟨u, ⟨hu,hv⟩, rfl⟩

theorem on_block (hx : Compatible X ψ) (hy : Compatible Y ψ) (b : Block)
    (u : V) {v : V} (hv : v ∈ X.prim b.m ⊓ Y.prim b.n) :
    metric R S ψ ((X.E^b.i) ((Y.E^b.j) u)) ((X.E^b.i) ((Y.E^b.j) v)) =
    (coeff b.m b.i * (-1:ℝ)^b.i) * (coeff b.n b.j * (-1:ℝ)^b.j) *
      twist X Y ψ b.m b.n u v := by
  change ψ _ (R.w (S.w _)) = _ * ψ u ((X.E^b.m) ((Y.E^b.n) v))
  rw [h.turn_both R S g b hv, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx.move,
    Nat.add_sub_of_le b.hi, h.exchange b.m (b.n-b.j), hy.move,
    Nat.add_sub_of_le b.hj, h.exchange b.m b.n]
  ring

theorem off_block (hx : Compatible X ψ) (hy : Compatible Y ψ)
    (a b : Block) (hab : a ≠ b) :
    ∀ x ∈ a.part X Y, ∀ y ∈ b.part X Y, metric R S ψ x y = 0 := by
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  change ψ ((X.E^a.i) ((Y.E^a.j) u)) (R.w (S.w ((X.E^b.i) ((Y.E^b.j) v)))) = 0
  rw [h.turn_both R S g b hv, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  suffices hh : ψ ((X.E^a.i) ((Y.E^a.j) u)) ((X.E^(b.m-b.i)) ((Y.E^(b.n-b.j)) v)) = 0 by
    rw [hh, mul_zero, mul_zero]
  have hi := b.hi
  have hj := b.hj
  by_cases e : a.m = b.m ∧ a.i = b.i
  · rw [h.exchange,h.exchange (b.m-b.i)]
    apply hy.off ((h.prim_stable g _).down_pow hu.2 _) ((h.prim_stable g _).down_pow hv.2 _)
    intro bad
    have ee : a.n = b.n ∧ a.j = b.j := by omega
    apply hab
    cases a
    cases b
    simp only [Block.mk.injEq] at *
    exact ⟨e.1,e.2,ee.1,ee.2⟩
  exact hx.off ((g.prim_stable h _).down_pow hu.1 _) ((g.prim_stable h _).down_pow hv.1 _)
    _ _ (by omega)

theorem positive (hx : Compatible X ψ) (hy : Compatible Y ψ) (hp : Polarized X Y ψ) :
    Positive (metric R S ψ) ⊤ := by
  rw [← h.parts g]
  apply Positive.span _ _ (h.off_block R S g hx hy)
  intro b
  constructor
  · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    rw [mul_apply_eq_comp,mul_apply_eq_comp,h.on_block R S g hx hy b u hv,
      h.on_block R S g hx hy b v hu, (hp b.m b.n).sym _ hu _ hv]
  rintro _ ⟨u,hu,rfl⟩ ne
  rw [mul_apply_eq_comp,h.on_block R S g hx hy b u hu]
  exact mul_pos (mul_pos (coeff_sign _ _) (coeff_sign _ _))
    ((hp b.m b.n).pos u hu (fun e => ne (by simp [e])))

end Along
end Nilsson.Wave
