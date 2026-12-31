module

public import Nilsson.FourMainVolume

/-! # Optimal padding at active and inactive places -/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain.Column

open Module Finset

universe u

variable {G K I : Type*} [Group G] [Field K]
  {C : CM G K I} {X : Column.{_,_,u} G K}

/-- At active places e records the signature difference. At an
inactive place, a version can carry either sign. Entries are
negated because the volume form is in dual slots. -/
def exponent (e : I → Option ℤ) {d : ℕ} (r : Fin d → Rows I) (i : I) : ℤ :=
  -((e i).getD (∑ j, sign (r j i)))

theorem balance (d m : ℕ) (e : I → Option ℤ) (parity : (d:ℤ)%2 = (m:ℤ)%2)
    (test : ∀ i a, e i = some a → Allowed d a ∧ |a| ≤ m) :
    ∃ r : Fin d → Rows I, ∀ i, Allowed m (-exponent e r i) := by
  have hh : Allowed d ((d:ℤ)%2) := by unfold Allowed; omega
  obtain ⟨f,hf⟩ := signs_iff.mp hh
  refine ⟨fun j _ => f j,fun i => ?_⟩
  unfold exponent
  rw [neg_neg]
  cases hi : e i with
  | none =>
    change Allowed m (∑ j, sign (f j))
    rw [hf]
    unfold Allowed
    omega
  | some a =>
    change Allowed m a
    obtain ⟨ha,hb⟩ := test i a hi
    rw [abs_le] at hb
    unfold Allowed at *
    omega

/-- The determinant test at length d+m on arbitrary versions is
only required when all conjugate exponents cancel. The bound m may
be zero, as for the vector case of type D. -/
theorem bounded_volume (e : I → Option ℤ) (m : ℕ)
    (parity : (finrank K X.V:ℤ)%2 = (m:ℤ)%2)
    (bound : ∀ i a, e i = some a → Allowed (finrank K X.V) a ∧ |a| ≤ m)
    (available : ∀ r : Fin (finrank K X.V) → Rows I,
      ∃ (Y : Fin (finrank K X.V) → Column.{_,_,u} G K)
        (change : ∀ i, Version C X (Y i)),
        C.Test m (exponent e r) fun g z => ∀ v, (z:K) * (finBasis K X.V).det v =
          (finBasis K X.V).det fun i => (change i).e.symm ((Y i).act g ((change i).e (v i)))) :
    Volume C X := by
  obtain ⟨r,h⟩ := balance _ m e parity bound
  obtain ⟨Y,change,test⟩ := available r
  exact .padded ⟨Y,change,m,_,h,test⟩

/-- The actual active signatures give the parity automatically
when the maximum is attained. -/
theorem signature {d m : ℕ} (e : I → Option ℤ)
    (active : ∀ i a, e i = some a → ∃ p q : ℕ, p+q = d ∧ a = (p:ℤ)-q ∧ |a| ≤ m)
    (attain : ∃ i a, e i = some a ∧ |a| = m) :
    (d:ℤ)%2 = (m:ℤ)%2 ∧ (∀ i a, e i = some a → Allowed d a ∧ |a| ≤ m) := by
  constructor
  · obtain ⟨i,a,hi,ha⟩ := attain
    obtain ⟨p,q,hpq,h,_⟩ := active i a hi
    rcases abs_cases a with ⟨h',_⟩|⟨h',_⟩ <;> omega
  intro i a hi
  obtain ⟨p,q,hpq,h,ha⟩ := active i a hi
  exact ⟨by unfold Allowed; omega,ha⟩

end Nilsson.FourMain.Column

#print axioms Nilsson.FourMain.Column.balance
#print axioms Nilsson.FourMain.Column.bounded_volume
#print axioms Nilsson.FourMain.Column.signature
