module

public import Nilsson.RankResidual

/-! The numerical scalar factor in the hypersurface endomorphism algebra.
With W a nonzero vanishing summand the scalar survives every numerical test. -/
@[expose] public section
noncomputable section
namespace Nilsson.CycleRank
open Module LinearMap

variable {F k V : Type*} [Field F] [Field k] [CharZero k] [Algebra F k]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [Module F V] [IsScalarTower F k V]
  {J : Actions F k V} {p x y : End k V}

omit [FiniteDimensional k V] [CharZero k] in
theorem TraceUnit.sandwich (hp : TraceUnit J p) (mp : p ∈ J) (hx : x ∈ J)
    (hy : y ∈ J) : trace k V (((1-p)*x*(1-p))*y) = 0 := by
  have ha : (1-p)*x ∈ J := by rw [sub_mul,one_mul]; exact sub_mem hx (mul_mem mp hx)
  rw [trace_mul_comm,← mul_assoc]
  exact hp _ (mul_mem hy ha)

omit [FiniteDimensional k V] [CharZero k] in
theorem TraceUnit.expand (hp : TraceUnit J p) (mp : p ∈ J) (e : IsIdempotentElem p)
    (hx : x ∈ J) (hy : y ∈ J) (c d : k) :
    trace k V (((1-p)*(c • (1 : End k V)+x)*(1-p))*(d • (1 : End k V)+y)) =
      trace k V ((c • (1-p)) * (d • (1 : End k V)+y)) := by
  have he : trace k V ((1-p)*x*(1-p)) = 0 := by
    rw [mul_assoc,trace_mul_comm,mul_assoc,(compl_idem e).eq]
    exact hp _ hx
  rw [mul_add (1-p),mul_smul_comm,mul_one,add_mul,smul_mul_assoc,(compl_idem e).eq,
    add_mul,map_add,add_eq_left,mul_add,mul_smul_comm,mul_one,map_add,map_smul,he,
    smul_zero,zero_add]
  exact hp.sandwich mp hx hy

variable (W : Type*) [AddCommGroup W] [Module k W] [FiniteDimensional k W]

def block (c : F) (x : End k V) : End k (V × W) :=
  prodMap (algebraMap F k c • (1 : End k V)+x)
    (algebraMap F k c • (1 : End k W))

def complement (p : End k V) : End k (V × W) := prodMap (1-p) 1

/-- Equality against all rational correspondence tests in the given block model. -/
def SameTests (J : Actions F k V) (a b : End k (V × W)) : Prop :=
  ∀ (d : F) y, y ∈ J →
    trace k (V × W) (a * block W d y) = trace k (V × W) (b * block W d y)

omit [CharZero k] in
theorem scalar_tests (hp : TraceUnit J p) (mp : p ∈ J) (ep : IsIdempotentElem p)
    (c : F) (hx : x ∈ J) :
    SameTests W J (complement W p * block W c x * complement W p)
      (algebraMap F k c • complement W p) := by
  intro d y hy
  unfold complement block
  rw [← prodMap_smul,prodMap_mul,prodMap_mul,prodMap_mul,prodMap_mul,
    trace_prodMap',trace_prodMap',hp.expand mp ep hx hy,one_mul,mul_one]

theorem scalar_unique [Nontrivial W] (ep : IsIdempotentElem p)
    (a b : F) (h : SameTests W J (algebraMap F k a • complement W p)
      (algebraMap F k b • complement W p)) : a = b := by
  have he := h 1 0 (zero_mem _)
  have hc : trace k (V × W) (complement W p) ≠ 0 := by
    rw [complement,trace_prodMap',(compl_idem ep).isProj_range.trace,trace_one,
      ← Nat.cast_add,Nat.cast_ne_zero]
    exact (Nat.add_pos_right (finrank k (range (1-p))) (finrank_pos (R := k) (M := W))).ne'
  have hu : block W (1:F) (0 : End k V) = 1 := by
    rw [block,map_one,one_smul,one_smul,add_zero]
    rfl
  rw [hu,mul_one,mul_one,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
  exact (algebraMap F k).injective (mul_right_cancel₀ hc he)

/-- A single projector independent of the dimension of W, with the
scalar and no other action on the complementary numerical summand. -/
theorem corner_scalar [Nontrivial W] (hp : TraceUnit J p) (mp : p ∈ J)
    (ep : IsIdempotentElem p) (c : F) (hx : x ∈ J) :
    ∃! a : F, SameTests W J (complement W p * block W c x * complement W p)
      (algebraMap F k a • complement W p) := by
  have he := scalar_tests W hp mp ep c hx
  refine ⟨c,he,fun a ha => scalar_unique W (J := J) ep a c ?_⟩
  intro d y hy
  exact (ha d y hy).symm.trans (he d y hy)

end Nilsson.CycleRank
