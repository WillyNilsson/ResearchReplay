import Borel.Combine
import Borel.Cores
import Borel.Countable
import Borel.Rigidity

/-!
# Borel equidecomposition in Euclidean space, relative to two external inputs

The last theorem specializes to three dimensions. Its two hypothesis
arguments are mathematical statements, not Lean axioms. The first is a
Lebesgue-measurable matching, and the second is a null-set consequence of
Borel Ruziewicz rigidity for a finite set of proper motions.
-/

open Set Function MeasureTheory Bornology
namespace BorelRepair

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The required consequence of the measurable equidecomposition theorem
of Grabowski, Máthé and Pikhurko, Theorem 1.2. The pieces here are allowed
to be measurable in the *completion* of Lebesgue volume. -/
def MeasurableInput (d : ℕ) : Prop :=
  ∀ A B : Set (Space d), MeasurableSet A → MeasurableSet B →
    IsBounded A → IsBounded B → (interior A).Nonempty → (interior B).Nonempty →
    volume A = volume B → LebesgueEquidecomp (properMotions (Space d)) volume A B

/-- The null-set consequence of Slutsky, Theorem B (two centres),
together with existence of the finite spectral-gap rotation families.
No equidecomposition property appears in this hypothesis. -/
def RigidityInput (d : ℕ) : Prop :=
  ∃ S : Set (Space d → Space d), S.Finite ∧
    (∀ f ∈ S, (properMotions (Space d)).allow f) ∧ NullRigidity S volume

/-- An essentially Borel matching suffices, even if a Lebesgue decomposition
has not been supplied.
The scale changes do not occur among the final motions. -/
theorem euclidean_upgrade_offNull {d : ℕ} [NeZero d] (rigid : RigidityInput d)
    {A B : Set (Space d)} (ma : MeasurableSet A) (mb : MeasurableSet B)
    (ba : IsBounded A) (bb : IsBounded B)
    (ia : (interior A).Nonempty) (ib : (interior B).Nonempty)
    (match₀ : OffNull (properMotions (Space d)) volume A B) :
    Equidecomp (properMotions (Space d)) A B := by
  obtain ⟨R, fin, moves, rig⟩ := rigid
  let shift (k : Fin d → ℤ) (x : Space d) := x + intVec k
  let seed := R ∪ range shift
  have count : seed.Countable := fin.countable.union (countable_range shift)
  have allow : ∀ f ∈ seed, (properMotions (Space d)).allow f := by
    rintro f (hf | ⟨k, rfl⟩)
    · exact moves _ hf
    · exact proper_translation _
  obtain ⟨G, cg, proper, inc, normal, off⟩ :=
    match₀.countable seed count allow (tower (Space d)) tower_conjugate
  let T : Grid G ∅ (cube d) IsBounded (Fin d → ℤ) :=
    cubeGrid MeasurableSet.empty (fun _ _ _ => Iff.rfl) proper
      (fun k => inc (shift k) (.inr ⟨k, rfl⟩))
  let S : Scales G (cube d) IsBounded :=
    ⟨tower (Space d), normal, tower_bounded, tower_shrinks (isBounded_cube d)⟩
  have iso : ∀ f, G.allow f → Isometry f := fun f hf => proper_isometry (proper f hf)
  apply Equidecomp.mono (G := G) _ proper
  apply upgrade volume T S iso cg _ _ ma mb ba bb ia ib off
  · exact fun Y my ny => rig.noConcentration (fun f hf => inc f (.inl hf)) my ny
  · exact fun f hf E _ hz => (proper_measure volume (proper f hf) E).trans hz
  · exact fun i E _ hz => ⟨tower_null volume i E hz, tower_symm_null volume i E hz⟩

/-- Upgrade a supplied Lebesgue equidecomposition to an exact Borel one.
The scale changes do not occur among the final motions. -/
theorem euclidean_upgrade {d : ℕ} [NeZero d] (rigid : RigidityInput d)
    {A B : Set (Space d)} (ma : MeasurableSet A) (mb : MeasurableSet B)
    (ba : IsBounded A) (bb : IsBounded B)
    (ia : (interior A).Nonempty) (ib : (interior B).Nonempty)
    (match₀ : LebesgueEquidecomp (properMotions (Space d)) volume A B) :
    Equidecomp (properMotions (Space d)) A B :=
  euclidean_upgrade_offNull rigid ma mb ba bb ia ib (match₀.offNull ma mb)

/-- Conditional Euclidean result. The known dimension restrictions apply to
the inputs. The reduction itself only needs positive dimension. -/
theorem euclidean {d : ℕ} [NeZero d] (gmp : MeasurableInput d) (rigid : RigidityInput d)
    (A B : Set (Space d)) (ma : MeasurableSet A) (mb : MeasurableSet B)
    (ba : IsBounded A) (bb : IsBounded B)
    (ia : (interior A).Nonempty) (ib : (interior B).Nonempty)
    (vol : volume A = volume B) :
    Equidecomp (properMotions (Space d)) A B :=
  euclidean_upgrade rigid ma mb ba bb ia ib (gmp A B ma mb ba bb ia ib vol)

/-- Exact three-dimensional statement conditional on the two inputs.
Here MeasurableSet is the Borel σ-algebra. The conclusion requires finite
partitions of both entire sets and determinant-one rigid motions. -/
theorem problem466_of_inputs (gmp : MeasurableInput 3) (rigid : RigidityInput 3)
    (A B : Set (Space 3)) (ma : MeasurableSet A) (mb : MeasurableSet B)
    (ba : IsBounded A) (bb : IsBounded B)
    (ia : (interior A).Nonempty) (ib : (interior B).Nonempty)
    (vol : volume A = volume B) :
    Equidecomp (properMotions (Space 3)) A B :=
  euclidean gmp rigid A B ma mb ba bb ia ib vol

end BorelRepair
#print axioms BorelRepair.problem466_of_inputs
