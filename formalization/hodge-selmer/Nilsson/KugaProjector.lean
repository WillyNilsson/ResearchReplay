module

public import Nilsson.KugaTrace

/-! The orthogonal projection (eq:projector). The characterization
is independent of choices of bases or splittings. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module LinearMap

variable {K T : Type*} [Field K] [CharZero K] [AddCommGroup T] [Module K T]
    [FiniteDimensional K T] (Q : QuadraticForm K T) (hn : Regular Q)

local notation "C" => CliffordAlgebra Q

def coord : End K C →ₗ[K] T :=
  (duality Q hn).symm.toLinearMap.comp (testing Q)

def projector : End K (End K C) := (left Q).comp (coord Q hn)

theorem coord_left (x : T) : coord Q hn (left Q x) = x :=
  (duality Q hn).symm_apply_apply x

theorem project_left (x : T) : projector Q hn (left Q x) = left Q x :=
  congrArg (left Q) (coord_left Q hn x)

theorem project_idem : projector Q hn * projector Q hn = projector Q hn := by
  ext X : 1
  exact project_left Q hn (coord Q hn X)

theorem project_range : range (projector Q hn) = range (left Q) := by
  apply le_antisymm
  · rintro _ ⟨X,rfl⟩
    exact ⟨coord Q hn X,rfl⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨left Q x,project_left Q hn x⟩

theorem project_test (X : End K C) :
    testing Q (projector Q hn X) = testing Q X :=
  (duality Q hn).apply_symm_apply (testing Q X)

theorem orthogonal (X : End K C) (y : T) :
    trace K C ((X - projector Q hn X) * left Q y) = 0 := by
  rw [← testing_apply,map_sub,project_test,sub_self]
  rfl

theorem characterization (X Y : End K C) :
    projector Q hn X = Y ↔ Y ∈ range (left Q) ∧
      ∀ y, trace K C ((X - Y) * left Q y) = 0 := by
  constructor
  · rintro rfl
    exact ⟨⟨coord Q hn X,rfl⟩,orthogonal Q hn X⟩
  · rintro ⟨⟨t,rfl⟩,hy⟩
    have e : testing Q X = testing Q (left Q t) := by
      ext y
      apply sub_eq_zero.mp
      rw [← LinearMap.sub_apply,← map_sub,testing_apply]
      exact hy y
    change left Q (coord Q hn X) = left Q t
    apply congrArg (left Q)
    calc
      coord Q hn X = coord Q hn (left Q t) := congrArg (duality Q hn).symm e
      _ = t := coord_left Q hn t

theorem trace_symmetric (X Y : End K C) :
    trace K C (projector Q hn X * Y) = trace K C (X * projector Q hn Y) := by
  have hX := orthogonal Q hn X (coord Q hn Y)
  have hY := orthogonal Q hn Y (coord Q hn X)
  change trace K C ((X - projector Q hn X) * projector Q hn Y) = 0 at hX
  change trace K C ((Y - projector Q hn Y) * projector Q hn X) = 0 at hY
  rw [sub_mul,map_sub,sub_eq_zero] at hX hY
  rw [trace_mul_comm K _ Y,hY,trace_mul_comm,hX]

end Nilsson.Kuga
