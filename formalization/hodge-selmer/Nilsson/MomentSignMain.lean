module

public import Nilsson.MomentSignClasses

/-!
# Prescribing differences of the two pairing calculations

The sign condition in the mass formula is expressed directly through
the ordinary and twisted four-torsion cochain representatives. Their
sum is identified with the local cochain expression in eq:basesign.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Sign
open Finset

variable {I : Type*}

/-- Local inputs to the two pairing calculations, with a common f over x.
The ordinary and twisted four-Kummer lifts are u and w i. -/
structure Computation (D : Local I) where
  P : Type*
  [add : AddCommGroup P]
  T : Four D.R P
  f : D.G → P
  κ : D.G → D.G → F
  u : D.G → P
  w : I → D.G → P
  hf : ∀ g, T.proj (f g) = D.x g
  hu : ∀ g, T.proj (u g) = D.x g
  hw : ∀ i g, T.proj (w i g) = D.x g
  hu₀ : ∀ g h, deriv T.ordinary u g h = 0
  hw₀ : ∀ i g h, deriv (T.twisted (D.χ i).val) (w i) g h = 0
  hz : ∀ i g, T.inc (D.z i g) = w i g - u g
  hk : T.Corrects T.ordinary f D.y κ

attribute [instance] Computation.add

namespace Computation
variable {D : Local I} (C : Computation D)

def ordinary :=
  Classical.choose (C.T.difference_exists C.hf C.hu)

def twisted (i : I) :=
  Classical.choose (C.T.difference_exists C.hf (C.hw i))

def correction (t : D.H) (i : I) :=
  C.κ + scalarCup (D.χ i).val (D.γ + t.val)

/-- Correction validity and closedness of the representatives used below. -/
theorem valid (t : D.H) (i : I) :
    C.T.Corrects (C.T.twisted (D.χ i).val) C.f D.y (C.correction t i) ∧
    Closed (D.R.term C.ordinary D.y C.κ) ∧
    Closed (D.R.term (C.twisted i) D.y (C.correction t i)) := by
  obtain ⟨hc,a,a',ha,ha',ho,ht,_⟩ :=
    D.invariant_formula i t C.T C.hf C.hu (C.hw i) C.hu₀ (C.hw₀ i) (C.hz i) C.hk
  have he : a = C.ordinary := funext fun g =>
    C.T.inj ((ha g).trans (Classical.choose_spec (C.T.difference_exists C.hf C.hu) g).symm)
  have he' : a' = C.twisted i := funext fun g =>
    C.T.inj ((ha' g).trans (Classical.choose_spec (C.T.difference_exists C.hf (C.hw i)) g).symm)
  rw [he] at ho
  rw [he'] at ht
  exact ⟨hc,ho,ht⟩

def ordinaryValue := D.inv (D.R.term C.ordinary D.y C.κ)

def twistedValue (t : D.H) (i : I) :=
  D.inv (D.R.term (C.twisted i) D.y (C.correction t i))

theorem local_difference (t : D.H) (i : I) :
    C.twistedValue t i + C.ordinaryValue = D.bit (D.connecting.mkQ t) i := by
  have ha : ∀ g, C.T.inc (C.ordinary g) = C.u g - C.f g :=
    Classical.choose_spec (C.T.difference_exists C.hf C.hu)
  have ha' : ∀ g, C.T.inc (C.twisted i g) = C.w i g - C.f g :=
    Classical.choose_spec (C.T.difference_exists C.hf (C.hw i))
  rw [twistedValue,ordinaryValue,correction,← map_add,C.T.term_eq ha ha' (C.hz i),D.bit_mk]
  rfl

end Computation

variable {P : Type*} [Fintype P]
  (D : P → Local I) (C : ∀ v, Computation (D v))

/-- The finite sum in eq:basesign. Global application uses the
arithmetic identification of the left side with the two
Cassels--Tate pairings and zero invariants off P. -/
theorem basesign (t : ∀ v, (D v).H) (i : I) :
    (∑ v, (C v).twistedValue (t v) i) + (∑ v, (C v).ordinaryValue) =
      ∑ v, (D v).inv ((D v).R.cup ((D v).z i) (D v).y +
        scalarCup ((D v).χ i).val ((D v).γ + (t v).val)) := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  rw [(C v).local_difference,(D v).bit_mk]
  rfl

/-- Product of local orbit masses, prescribing every difference of the
two four-torsion calculations simultaneously. Each quotient class
may use any section s. -/
theorem pairing_mass [Fintype I] [DecidableEq I] [DecidableEq P]
    [∀ v, Fintype (D v).Classes] [∀ v, Finite (D v).M]
    (s : ∀ v, (D v).Classes → (D v).H)
    (hs : ∀ v t, (D v).connecting.mkQ (s v t) = t)
    (h : ∀ v, (D v).Admissible) (dual : ∀ v, Function.Injective (D v).pairing)
    (indep : LinearIndependent F (fun i v => (D v).χ i)) (η : I → F) :
    (∑ y : ∀ v, (D v).Classes, if
      (fun i => (∑ v, (C v).twistedValue (s v (y v)) i) + (∑ v, (C v).ordinaryValue)) = η then
      (∏ v, (Nat.card (D v).Stabilizer : ℝ)⁻¹) else 0) =
      (∏ v, ((Nat.card (D v).H : ℝ) / 2) * (Nat.card (D v).R.invariants : ℝ)⁻¹) /
        2 ^ Fintype.card I := by
  have he (y : ∀ v, (D v).Classes) (i : I) :
      (∑ v, (C v).twistedValue (s v (y v)) i) + (∑ v, (C v).ordinaryValue) =
        ∑ v, (D v).bit (y v) i := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    rw [(C v).local_difference,hs]
  simp_rw [he]
  exact oriented_mass D h dual indep η

end Nilsson.Sign
end
