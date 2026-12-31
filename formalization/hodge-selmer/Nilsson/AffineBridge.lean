module

public import Nilsson.AffineCells
public import Nilsson.AffinePage

/-!
Projecting the actual filtered chains to the cubical tangent homology.
The tests for the filtration descend through the two-face relations.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine
open Letter

variable {m r : ℕ}

def dir : Axis m → Letter m
  | .inl j => f j
  | .inr i => h i

theorem dir_tangent (a : Axis m) : tangent (dir a) = 1 := by cases a <;> rfl
theorem dir_injective : Function.Injective (dir (m := m)) := by
  rintro (a|a) (b|b) <;> simp [dir]

def rowAt (A : Chain m) : Axis m → D m
  | .inl j => A.1 j
  | .inr i => A.2 i

def project (A : Chain m) (p : Pos m) :=
  coeff (full o (dir p.2)) (rowAt A p.1)

theorem project_higher (A : Chain m) {Y : Chain m} (hY : Y ∈ higher m) :
    project (A+Y) = project A := by
  funext p
  have ha : rowAt (A+Y) p.1 = rowAt A p.1 + rowAt Y p.1 := by cases p.1 <;> rfl
  have hy : rowAt Y p.1 ∈ filtration m 1 := by
    cases p.1 with
    | inl j => exact hY.1 j
    | inr i => exact hY.2 i
  have hc : count (full o (dir p.2)) ≤ 1 := by rw [full_count,dir_tangent]; simp [tangent]
  rw [project,ha,map_add,detect hc hy,add_zero]
  rfl

theorem project_surjective : Function.Surjective (project (m := m)) := by
  intro X
  let row (l : Axis m) : D m := ∑ t, X (l,t) • term (full o (dir t))
  let A : Chain m := (row ∘ g, row ∘ k)
  have he (l : Axis m) : rowAt A l = row l := by cases l <;> rfl
  refine ⟨A,?_⟩
  funext p
  rcases p with ⟨l,t|t⟩ <;> simp [project,he,row,coordinate (dir _) _ (dir_tangent _),dir_injective.eq_iff]

variable {R : Type*} [CommRing R]

def Jn (X : Normal R m) (j t : Fin m) := fill X (g j,g t)
def dn (X : Normal R m) (j i : Fin m) := fill X (g j,k i)
def bn (X : Normal R m) (i j : Fin m) := fill X (k i,g j)

def Compatible (X : Normal R m) : Prop :=
  ∀ j i : Fin m, i.val = 0 ∨ i.val = j.val+1 → dn X j i = bn X i j

structure OnPage (r : ℕ) (X : Normal R m) : Prop where
  mixed : Compatible X
  symmetric : ∀ j t, Jn X j t = Jn X t j
  support : ∀ j t, depth j t < r → Jn X j t = 0

def Whole (X : Normal R m) : Prop := Compatible X ∧ ∀ j t, Jn X j t = 0

theorem normalized_kept (A : cycles R m) (p : Pos m) (hp : kept p) :
    fill (normalize R m A) p = A.val p := by
  rw [fill,dite_eq_left hp]
  rfl

theorem normalized_J (A : cycles R m) (j t : Fin m) :
    Jn (normalize R m A) j t = A.val (g j,g t) := by
  by_cases h : kept (g j,g t)
  · exact normalized_kept _ _ h
  rw [Jn,fill,dite_eq_right h]
  rw [kept_gg] at h
  have e : j = t := by omega
  subst t
  exact (A.property j (by omega)).symm

def readCycle (A : Chain m) (hc : project A ∈ cycles ℚ m) := normalize ℚ m ⟨project A,hc⟩

theorem read_J (A : Chain m) (hc : project A ∈ cycles ℚ m) :
    Jn (readCycle A hc) = J A := funext fun _ => funext fun _ => normalized_J _ _ _

theorem read_mixed (A : Chain m) (hc : project A ∈ cycles ℚ m) :
    Compatible (readCycle A hc) ↔
      ∀ j i : Fin m, i.val = 0 ∨ i.val = j.val+1 → d A j i = b A i j := by
  have e (j i : Fin m) (hi : i.val = 0 ∨ i.val = j.val+1) :
      dn (readCycle A hc) j i = d A j i := normalized_kept _ (g j,k i) hi
  have f (i j : Fin m) : bn (readCycle A hc) i j = b A i j := normalized_kept _ _ (kept_kg i j)
  exact ⟨fun h j i hi => (e j i hi).symm.trans ((h _ _ hi).trans (f _ _)),
    fun h j i hi => (e j i hi).trans ((h _ _ hi).trans (f _ _).symm)⟩

theorem read_page (hr : 2 ≤ r) (A : Chain m) (hc : project A ∈ cycles ℚ m) :
    Survives r A ↔ OnPage r (readCycle A hc) := by
  rw [page_iff hr]
  constructor
  · intro h
    refine ⟨(read_mixed _ _).mpr h.mixed,?_,?_⟩
    · rw [read_J]; exact h.symmetric
    rw [read_J]; exact h.support
  intro h
  refine ⟨hc,?_,(read_mixed _ _).mp h.mixed,?_⟩
  · rw [← read_J A hc]; exact h.symmetric
  rw [← read_J A hc]; exact h.support

theorem read_whole (A : Chain m) (hc : project A ∈ cycles ℚ m) :
    Lifts A ↔ Whole (readCycle A hc) := by
  rw [full_iff,Whole,read_J,read_mixed,and_comm]

/-- Lift the homology class with the specified boundary predicate. -/
def ClassLift (P : D m → Prop) (q : TangentH1 ℚ m) : Prop :=
  ∃ (A : Chain m) (hc : project A ∈ cycles ℚ m),
    Submodule.Quotient.mk (⟨project A,hc⟩ : cycles ℚ m) = q ∧ P (boundary A)

theorem class_iff (P : D m → Prop) (C : Normal ℚ m → Prop)
    (test : ∀ A hc, (∃ Y ∈ higher m, P (boundary (A+Y))) ↔ C (readCycle A hc))
    (q : TangentH1 ℚ m) :
    ClassLift P q ↔ C (normalEquiv ℚ m q) := by
  constructor
  · rintro ⟨A,hc,rfl,ha⟩
    rw [normalEquiv_mk]
    exact (test A hc).mp ⟨0,(higher _).zero_mem,by simpa⟩
  intro h
  obtain ⟨B,rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [normalEquiv_mk] at h
  obtain ⟨A,he⟩ := project_surjective B.val
  have hc : project A ∈ cycles ℚ m := he.symm ▸ B.property
  have hu : (⟨project A,hc⟩ : cycles ℚ m) = B := Subtype.ext he
  rw [← hu] at h
  obtain ⟨Y,hY,hy⟩ := (test A hc).mpr h
  refine ⟨A+Y,by rw [project_higher A hY]; exact hc,?_,hy⟩
  exact congrArg Submodule.Quotient.mk (Subtype.ext ((project_higher A hY).trans he))

theorem class_page_iff (hr : 2 ≤ r) (q : TangentH1 ℚ m) :
    ClassLift (· ∈ filtration m r) q ↔ OnPage r (normalEquiv ℚ m q) :=
  class_iff _ _ (read_page hr) q

theorem class_full_iff (q : TangentH1 ℚ m) :
    ClassLift (· = 0) q ↔ Whole (normalEquiv ℚ m q) :=
  class_iff _ _ read_whole q

end Nilsson.Affine
