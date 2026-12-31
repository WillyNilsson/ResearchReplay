module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Four slots suffice on the CM subproduct

Use one coordinate for each conjugate pair. The ratio from flipping
a plus sign to a minus sign is independent of the other coordinates.
Over the algebraically closed coefficient field it is a square.
This gives a direct pointwise proof of the stabilizer conclusion,
without a separate Tannakian recognition on the CM subproduct.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain

open Finset
open scoped Classical

variable {G K I : Type*} [Group G] [Field K]

abbrev Rows (I : Type*) := I → Bool
def sign (x : Bool) : ℤ := if x then 1 else -1
def axis (i : I) (z : Kˣ) (r : Rows I) : Kˣ := if r i then z else z⁻¹

/-- All two-line evaluations and all four-line comparisons among
the CM eigenlines are fixed. The image of H contains each conjugate
of the circle. -/
structure CM (G K I : Type*) [Group G] [Field K] where
  line : G →* (Rows I → Kˣ)
  H : Subgroup G
  pair : ∀ g r, line g r * line g (fun i => !(r i)) = 1
  four : ∀ g r s t u, (∀ i, sign (r i) + sign (s i) = sign (t i) + sign (u i)) →
    line g r * line g s = line g t * line g u
  circle : ∀ i z, ∃ h ∈ H, line h = axis i z

namespace CM
variable (C : CM G K I)

def trivial (g : G) := C.line g = 1

theorem trivial_iff (g : G) : C.trivial g ↔ ∀ r, C.line g r = 1 := funext_iff

theorem correct {g h : G} (hg : C.trivial g) (hh : C.trivial h) :
    C.trivial (h⁻¹ * g) := by
  unfold trivial at *
  rw [map_mul,map_inv,hg,hh,inv_one,one_mul]

private def Flat (g : G) (i : I) := ∀ r s : Rows I,
  (∀ j, j ≠ i → r j = s j) → C.line g r = C.line g s

private theorem update_eq (g : G) (i : I) (r s : Rows I)
    (rs : ∀ j, j ≠ i → r j = s j) (ri : r i = true) (si : s i = false) :
    C.line g r * C.line g (fun _ => false) =
    C.line g s * C.line g (fun j => decide (j = i)) := by
  apply C.four
  intro j
  by_cases hj : j = i
  · subst j
    simp [ri,si,add_comm]
  simp [rs j hj,hj]

variable [IsAlgClosed K]

private theorem flatten (g : G) (i : I) :
    ∃ h ∈ C.H, C.Flat (h⁻¹ * g) i ∧ ∀ j, j ≠ i → C.Flat g j → C.Flat (h⁻¹ * g) j := by
  let a := C.line g (fun j => decide (j = i))
  let b := C.line g (fun _ => false)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq ((a / b : Kˣ) : K) zero_lt_two
  have hn : x ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 2 ≠ 0)] at hx
    exact (a/b).ne_zero hx.symm
  let z : Kˣ := Units.mk0 x hn
  have hz : z ^ 2 = a / b := Units.ext (by rw [pow_two]; rw [pow_two] at hx; exact hx)
  obtain ⟨h,hh,he⟩ := C.circle i z
  have eq (r : Rows I) : C.line (h⁻¹ * g) r = (axis i z r)⁻¹ * C.line g r := by
    rw [map_mul,map_inv,he]; rfl
  have flip (r s : Rows I) (hrs : ∀ j, j ≠ i → r j = s j)
      (hr : r i = true) (hs : s i = false) :
      C.line (h⁻¹ * g) r = C.line (h⁻¹ * g) s := by
    have e : C.line g r * b = C.line g s * a := C.update_eq g i r s hrs hr hs
    have hh : C.line g r = z ^ 2 * C.line g s := by
      rw [hz,mul_comm (a/b),← mul_div_assoc,eq_div_iff_mul_eq']
      exact e
    rw [eq,eq,hh]
    simp [axis,hr,hs,pow_two,← mul_assoc]
  refine ⟨h,hh,?_,?_⟩
  · intro r s hrs
    by_cases hr : r i = s i
    · apply congrArg (C.line (h⁻¹ * g))
      exact funext fun j => if hji : j = i then by rwa [hji] else hrs j hji
    cases er : r i <;> cases es : s i
    · exact (hr (er.trans es.symm)).elim
    · exact (flip s r (fun j hj => (hrs j hj).symm) es er).symm
    · exact flip r s hrs er es
    exact (hr (er.trans es.symm)).elim
  · intro j hj hjg r s hrs
    rw [eq,eq,hjg r s hrs]
    simp [axis,hrs i (Ne.symm hj)]

private theorem flatten_set (g : G) (s : Finset I) :
    ∃ h ∈ C.H, ∀ i ∈ s, C.Flat (h⁻¹ * g) i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,C.H.one_mem,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,ha,e⟩ := ih
    obtain ⟨b,hb,hb',hs⟩ := C.flatten (a⁻¹ * g) i
    refine ⟨a*b,C.H.mul_mem ha hb,?_⟩
    rw [mul_inv_rev,mul_assoc]
    intro j hj
    rcases mem_insert.mp hj with rfl|h
    · exact hb'
    exact hs j (by rintro rfl; contradiction) (e j h)

omit [IsAlgClosed K] in
private theorem flat_const (g : G) (hf : ∀ i, C.Flat g i) (s : Finset I)
    (r t : Rows I) (ht : ∀ j, j ∉ s → r j = t j) : C.line g r = C.line g t := by
  induction s using Finset.induction_on generalizing t with
  | empty => rw [show r = t from funext fun j => ht j (by simp)]
  | @insert i s hi ih =>
    refine (ih (Function.update t i (r i)) ?_).trans (hf i _ _ ?_)
    · intro j hj
      by_cases h : j = i
      · simp [h]
      rw [Function.update_of_ne h]
      exact ht j (by simp [hj,h])
    exact fun j hj => Function.update_of_ne hj _ _

/-- Lemma cm, also for the restriction of any larger stabilizer.
The two-coordinate rule eliminates all relative scalars, and the
last constant sign is itself the value of one conjugate circle. -/
theorem normalize [Fintype I] [Nonempty I] (g : G) :
    ∃ h ∈ C.H, C.trivial (h⁻¹ * g) := by
  obtain ⟨a,ha,e⟩ := C.flatten_set g univ
  let v := a⁻¹ * g
  let z := C.line v (fun _ => false)
  have he (r : Rows I) : C.line v r = z :=
    C.flat_const v (fun i => e i (mem_univ i)) univ _ _ (by simp)
  have hz : z * z = 1 := by
    have h := C.pair v (fun _ => false)
    rwa [he,he] at h
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨b,hb,hb'⟩ := C.circle i z
  have hline : C.line b = C.line v := by
    rw [hb']
    ext1 r
    rw [he]
    simp [axis,inv_eq_of_mul_eq_one_right hz]
  refine ⟨a*b,C.H.mul_mem ha hb,?_⟩
  rw [mul_inv_rev,mul_assoc]
  unfold trivial
  rw [map_mul,map_inv,hline]
  exact inv_mul_cancel _

end CM
end Nilsson.FourMain

#print axioms Nilsson.FourMain.CM.normalize
