module

public import Nilsson.ZariskiPolynomials

/-! Pointwise and vector-valued equations transfer from a generating
set to its polynomial closure. -/
@[expose] public section
noncomputable section
namespace Nilsson.MatrixClosure
open Module LinearMap

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

variable (R : GL K V → GL K W → Prop)

variable (S : Set (GL K V)) (u : GL K V)

theorem basic (h : u ∈ S) : Locus S u := fun _ _ e => e u h

theorem monotone {T : Set (GL K V)} (h : S ⊆ T) (hu : Locus S u) : Locus T u :=
  fun p hp he => hu p hp (fun v hv => he v (h hv))

theorem closed_locus : Closed {v | Locus S v} := by
  intro v hv p hp hzero
  exact hv p hp (fun w hw => hw p hp hzero)

theorem test (hu : Locus S u)
    {p q : GL K V → K} (hp : p ∈ poly K V) (hq : q ∈ poly K V)
    (he : ∀ a ∈ S, p a = q a) : p u = q u :=
  sub_eq_zero.mp (hu _ (sub_mem hp hq) (fun a ha => sub_eq_zero.mpr (he a ha)))

theorem separate {x y : W} (h : ∀ l : Dual K W, l x = l y) : x = y := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro d
  rw [map_sub,h,sub_self]

theorem commute (hu : Locus S u) (f : End K V)
    (hf : ∀ v ∈ S, ∀ x, v (f x) = f (v x)) (x : V) :
    u (f x) = f (u x) := by
  apply separate (K := K)
  intro d
  refine test S u hu (entry_mem (f x) d) (entry_mem x (d.comp f)) ?_
  intro v hv
  exact congrArg d (hf v hv x)

theorem bilinear [FiniteDimensional K V] (P : LinearMap.BilinForm K V) (x y : V) :
    (fun v : GL K V => P (v x) (v y)) ∈ poly K V := by
  let b := finBasis K V
  have he : (fun v : GL K V => P (v x) (v y)) =
      ∑ i, entry x (b.coord i) * entry y (P (b i)) := by
    funext v
    have e := congrArg (fun z => P z (v y)) (b.sum_repr (v x))
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at e
    rw [Finset.sum_apply]
    exact e.symm
  rw [he]
  exact Subalgebra.sum_mem _ (fun i _ => mul_mem (entry_mem _ _) (entry_mem _ _))

theorem pairing [FiniteDimensional K V] (hu : Locus S u) (P : LinearMap.BilinForm K V)
    (he : ∀ a ∈ S, ∀ x y, P (a x) (a y) = P x y) (x y : V) :
    P (u x) (u y) = P x y :=
  test S u hu (bilinear P x y) ((poly K V).algebraMap_mem (P x y)) (fun v hv => he v hv x y)

end Nilsson.MatrixClosure
