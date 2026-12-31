module

public import Nilsson.WaveRational

/-! Numerical detection on rational diagonal wave kernels, including
passage along a degree-one map and comparison with cycle tests. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wave
open Module LinearMap
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℚ V]
variable {X Y : Axis V} {D : Diagonal X} {ψ : Pairing V}

/-- One positive rational test for every nonzero closed rational class,
using the pairing with its fixed degree signs. -/
def Detects (D : Diagonal X) (ψ : Pairing V) : Prop :=
  ∀ k, ∀ x ∈ D.closed k, x ≠ 0 → ∃ y ∈ D.closed (-k), 0 < ψ x y

theorem RationalCup.detects [FiniteDimensional ℝ V] [IsScalarTower ℚ ℝ V]
    (h : RationalCup D Y) (a : Along X Y) (b : Along Y X)
    (hx : Compatible X ψ) (hy : Compatible Y ψ) (hs : Separates ψ)
    (hp : Polarized X Y ψ) : Detects D ψ := by
  obtain ⟨R⟩ := hx.rotation hs
  obtain ⟨S⟩ := hy.rotation hs
  intro k x hclosed ne
  obtain ⟨hx',zero⟩ := D.mem_closed.mp hclosed
  have hc : X.E (S.w x) = 0 := by rw [a.rot_op,zero,map_zero]
  have hg := D.wave _ _ (h.turn S hx')
  refine ⟨S.w x,D.mem_closed.mpr ⟨h.turn S hx',hc⟩,?_⟩
  have hw : S.w x ∈ X.prim 0 := ⟨hg,mem_ker.mpr (by simpa using hc)⟩
  have eq : R.w (S.w x) = S.w x := by simpa [coeff] using R.rule 0 0 le_rfl _ hw
  have pos := (a.positive R S b hx hy hp).pos x trivial ne
  change 0 < ψ x (R.w (S.w x)) at pos
  rwa [eq] at pos

theorem Detects.nonzero (h : Detects D ψ) {k : ℤ} {x : V} (hx : x ∈ D.closed k)
    (ne : x ≠ 0) : ∃ y ∈ D.closed (-k), ψ x y ≠ 0 := by
  obtain ⟨y,hy,he⟩ := h k x hx ne
  exact ⟨y,hy,he.ne'⟩

theorem Detects.trace_positive [IsScalarTower ℚ ℝ V] (h : Detects D ψ) (d p : ℕ) (τ : Pairing V)
    (sign : ∀ x ∈ D.G ((d:ℤ)-2*p), ∀ y ∈ D.G (-((d:ℤ)-2*p)),
      ψ x y = (-1:ℝ)^p * τ x y)
    (x : V) (hx : x ∈ D.closed ((d:ℤ)-2*p)) (ne : x ≠ 0) :
    ∃ y ∈ D.closed (-((d:ℤ)-2*p)), 0 < τ x y := by
  obtain ⟨y,hy,hh⟩ := h _ x hx ne
  rw [sign _ hx.1 _ hy.1] at hh
  refine ⟨(-1:ℚ)^p • y,Submodule.smul_mem _ _ hy,?_⟩
  rw [← Rat.cast_smul_eq_qsmul ℝ,map_smul,smul_eq_mul]
  push_cast
  exact hh

section DegreeOne
variable {W : Type*} [AddCommGroup W] [Module ℝ W] [Module ℚ W]
variable {X' : Axis W} {D' : Diagonal X'} {ψ' : Pairing W}

/-- The degree-one map and its adjoint on cohomology. Naturality
of the wave is assumed only for pullback. -/
structure DegreeOne (D : Diagonal X) (D' : Diagonal X') (ψ : Pairing V) (ψ' : Pairing W) where
  pull : V →ₗ[ℝ] W
  push : W →ₗ[ℝ] V
  left : ∀ k x, x ∈ D.closed k → push (pull x) = x
  pre : ∀ k x, x ∈ D.G k → pull x ∈ D'.G k
  post : ∀ k y, y ∈ D'.G k → push y ∈ D.G k
  natural : ∀ x, pull (X.E x) = X'.E (pull x)
  adj : ∀ x y, ψ x (push y) = ψ' (pull x) y

namespace DegreeOne
variable (f : DegreeOne D D' ψ ψ')
include f

theorem closed_pull {k : ℤ} {x : V} (hx : x ∈ D.closed k) : f.pull x ∈ D'.closed k := by
  obtain ⟨hg,hk⟩ := D.mem_closed.mp hx
  apply D'.mem_closed.mpr
  exact ⟨f.pre _ _ hg, by rw [← f.natural,hk,map_zero]⟩

theorem commutes [FiniteDimensional ℝ V] (hx : Compatible X ψ)
    (hx' : Compatible X' ψ') (hs : Separates ψ) (y : W) :
    X.E (f.push y) = f.push (X'.E y) := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro l
  obtain ⟨x,rfl⟩ := hs.perfect.2 l
  rw [map_sub,sub_eq_zero,← neg_inj,← hx.skew,f.adj,f.natural,hx'.skew,f.adj]

theorem closed_push [FiniteDimensional ℝ V] (hx : Compatible X ψ)
    (hx' : Compatible X' ψ') (hs : Separates ψ) {k : ℤ} {y : W} (hy : y ∈ D'.closed k) :
    f.push y ∈ D.closed k := by
  obtain ⟨hg,hk⟩ := D'.mem_closed.mp hy
  exact D.mem_closed.mpr ⟨f.post _ _ hg,by rw [f.commutes hx hx' hs,hk,map_zero]⟩

theorem descend [FiniteDimensional ℝ V] (hx : Compatible X ψ)
    (hx' : Compatible X' ψ') (hs : Separates ψ) (hd : Detects D' ψ') :
    Detects D ψ := by
  intro k x hk ne
  have he : f.pull x ≠ 0 := by
    intro e
    apply ne
    rw [← f.left k _ hk,e,map_zero]
  obtain ⟨y,hy,hpos⟩ := hd k _ (f.closed_pull hk) he
  exact ⟨f.push y,f.closed_push hx hx' hs hy,by rwa [f.adj]⟩

end DegreeOne
end DegreeOne

section Rational

/-- Rational values of the trace on the closed rational classes.
No dimension relation for these kernels is part of the hypothesis. -/
structure RationalTrace (D : Diagonal X) (ψ : Pairing V) where
  B : ∀ k : ℤ, D.closed k →ₗ[ℚ] Dual ℚ (D.closed (-k))
  agree : ∀ k x y, (B k x y : ℝ) = ψ x y

namespace RationalTrace
variable (t : RationalTrace D ψ)
include t

theorem injective (h : Detects D ψ) (k : ℤ) : Function.Injective (t.B k) := by
  intro x y he
  by_contra hn
  have ne : ((x-y : D.closed k) : V) ≠ 0 := fun e => hn (sub_eq_zero.mp (Subtype.ext e))
  obtain ⟨z,hz,hpos⟩ := h k _ (x-y).2 ne
  rw [← t.agree k (x-y) ⟨z,hz⟩,map_sub,he,sub_self,LinearMap.zero_apply,Rat.cast_zero] at hpos
  exact lt_irrefl _ hpos

theorem dimension (h : Detects D ψ) (k : ℤ) :
    finrank ℚ (D.closed k) ≤ finrank ℚ (D.closed (-k)) :=
  (LinearMap.finrank_le_finrank_of_injective (t.injective h k)).trans_eq Subspace.dual_finrank_eq

theorem perfect (h : Detects D ψ) (k : ℤ) : Function.Bijective (t.B k) := by
  have he := t.dimension h (-k)
  rw [neg_neg] at he
  have eq := (le_antisymm (t.dimension h k) he).trans Subspace.dual_finrank_eq.symm
  exact ⟨t.injective h k,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp (t.injective h k)⟩

end RationalTrace
end Rational
end Nilsson.Wave
