module

public import Nilsson.KugaProjector

/-! A transformation fixes the trace projector under conjugation exactly
when it normalizes the Clifford vectors. The induced map is orthogonal. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module LinearMap

variable {K T : Type*} [Field K] [CharZero K] [AddCommGroup T] [Module K T]
    [FiniteDimensional K T] (Q : QuadraticForm K T) (hn : Regular Q)

local notation "C" => CliffordAlgebra Q
local notation "Aut" => (C ≃ₗ[K] C)

variable (u : CliffordAlgebra Q ≃ₗ[K] CliffordAlgebra Q)

def Fix : Prop := ∀ X : End K C, projector Q hn (u.conj X) = u.conj (projector Q hn X)

def Normal : Prop := ∀ x : T, u.conj (left Q x) ∈ range (left Q)

def Action (g : T ≃ₗ[K] T) : Prop := ∀ x : T, u.conj (left Q x) = left Q (g x)

def induced : T →ₗ[K] T :=
  (coord Q hn).comp (u.conj.toLinearMap.comp (left Q))

theorem Fix.normal (h : Fix Q hn u) : Normal Q u := by
  intro x
  rw [← project_range Q hn]
  exact ⟨_,(h (left Q x)).trans (congrArg u.conj (project_left Q hn x))⟩

theorem induced_eq (h : Normal Q u) (x : T) :
    u.conj (left Q x) = left Q (induced Q hn u x) := by
  change u.conj (left Q x) = left Q (coord Q hn (u.conj (left Q x)))
  obtain ⟨y,hy⟩ := h x
  rw [← hy,coord_left]

theorem induced_inj (h : Normal Q u) : Function.Injective (induced Q hn u) := by
  intro x y he
  apply left_inj Q hn
  apply u.conj.injective
  rw [induced_eq Q hn u h x,induced_eq Q hn u h y,he]

def motion (h : Normal Q u) : T ≃ₗ[K] T :=
  LinearEquiv.ofInjectiveOfFinrankEq (induced Q hn u) (induced_inj Q hn u h) rfl

theorem action (h : Normal Q u) : Action Q u (motion Q hn u h) :=
  induced_eq Q hn u h

omit [CharZero K] [FiniteDimensional K T] in
theorem conj_product (X Y : End K C) : u.conj (X * Y) = u.conj X * u.conj Y :=
  map_mul (u.conjAlgEquiv K) X Y

theorem Action.fix {g : T ≃ₗ[K] T} (h : Action Q u g) : Fix Q hn u := by
  intro X
  apply (characterization Q hn _ _).mpr
  constructor
  · exact ⟨g (coord Q hn X),(h _).symm⟩
  · intro y
    obtain ⟨x,rfl⟩ := g.surjective y
    rw [← h,← map_sub,← conj_product,trace_conj']
    exact orthogonal Q hn X x

theorem fix_iff : Fix Q hn u ↔ Normal Q u :=
  ⟨Fix.normal Q hn u,fun h => Action.fix Q hn u (action Q hn u h)⟩

theorem Action.orthogonal {g : T ≃ₗ[K] T} (h : Action Q u g) (x : T) :
    Q (g x) = Q x := by
  let : FiniteDimensional K C := finite Q
  have he : u.conj (left Q x * left Q x) = left Q (g x) * left Q (g x) := by
    rw [conj_product,h]
  have hh := congrArg (trace K C) he
  rw [trace_conj',square,square,map_smul,map_smul,trace_one,smul_eq_mul,smul_eq_mul] at hh
  exact mul_right_cancel₀ (size_ne_zero Q) hh.symm

include hn in
theorem Action.unique {g f : T ≃ₗ[K] T} (hg : Action Q u g) (hf : Action Q u f) :
    g = f := by
  ext x
  exact left_inj Q hn ((hg x).symm.trans (hf x))

theorem recognize : Fix Q hn u ↔
    ∃! g : T ≃ₗ[K] T, Action Q u g ∧ ∀ x, Q (g x) = Q x := by
  constructor
  · intro h
    have hg := action Q hn u (Fix.normal Q hn u h)
    exact ⟨_,⟨hg,Action.orthogonal Q u hg⟩,fun _ hf => Action.unique Q hn u hf.1 hg⟩
  · rintro ⟨g,⟨hg,_⟩,_⟩
    exact Action.fix Q hn u hg

end Nilsson.Kuga
