module

public import Nilsson.MomentSignLift
public import Nilsson.MomentSignFormula
public import Nilsson.FairBits

/-!
# The oriented-lift sign test with arbitrary invariant weights

The quotient space and bit functions come from the cochain model.
No permutation or translation rule is an input.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Sign

namespace Local
variable {I : Type*} (D : Local I)

/-- Difference of the two local invariants at every scalar translate
of the oriented lift. The two representatives are constructed along
with the correction for the twisted action. -/
theorem invariant_formula (i : I) (t : D.H) {P : Type*} [AddCommGroup P] (T : Four D.R P)
    {f u w : D.G → P} {κ : D.G → D.G → F}
    (hf : ∀ g, T.proj (f g) = D.x g) (hu : ∀ g, T.proj (u g) = D.x g)
    (hw : ∀ g, T.proj (w g) = D.x g)
    (hu₀ : ∀ g h, deriv T.ordinary u g h = 0)
    (hw₀ : ∀ g h, deriv (T.twisted (D.χ i).val) w g h = 0)
    (hz : ∀ g, T.inc (D.z i g) = w g - u g)
    (hk : T.Corrects T.ordinary f D.y κ) :
    let κ' := κ + scalarCup (D.χ i).val (D.γ + t.val)
    T.Corrects (T.twisted (D.χ i).val) f D.y κ' ∧
    ∃ a a' : D.G → D.M, (∀ g, T.inc (a g) = u g - f g) ∧
      (∀ g, T.inc (a' g) = w g - f g) ∧
      Closed (D.R.term a D.y κ) ∧ Closed (D.R.term a' D.y κ') ∧
      D.inv (D.R.term a' D.y κ') + D.inv (D.R.term a D.y κ) =
        D.bit (D.connecting.mkQ t) i := by
  obtain ⟨hc,a,a',z,ha,ha',hz',_,h₁,h₂,he⟩ :=
    T.local_sign_formula (D.characters (D.χ i)) D.hy
      (D.R.shift_lift D.lift (D.characters t)) hf hu hw hu₀ hw₀ hk
  have hez : z = D.z i := funext fun g => T.inj ((hz' g).trans (hz g).symm)
  refine ⟨hc,a,a',ha,ha',h₁,h₂,?_⟩
  rw [← map_add,he,hez,D.bit_mk]
  rfl

/-- Kummer isotropy implies invariance under changes of the four-Kummer
lift whose projected difference is w. -/
theorem kummer_invariant (i : I) (γ : D.G → F) (w : D.G → D.M)
    (h : D.inv (D.R.cup w D.y) = 0) :
    D.inv (D.R.sign (D.χ i).val (D.z i + w) D.y γ) = D.test γ i := by
  rw [D.R.shift_kummer,map_add,h,add_zero]
  rfl

end Local

/-- Finite local mass identity in Lemma fairbits, now on the quotients
by the actual connecting images, with signs evaluated by eq:basesign. -/
theorem oriented_fair_bits {P I : Type*} [Fintype P] [Fintype I] [DecidableEq P]
    [DecidableEq I] (D : P → Local I) [∀ v, Fintype (D v).Classes]
    (dual : ∀ v, Function.Injective (D v).pairing)
    (indep : LinearIndependent F (fun i v => (D v).χ i))
    (wt : (∀ v, (D v).Classes) → ℝ)
    (invariant : ∀ (t : ∀ v, (D v).H) y, wt (fun v => (D v).move (t v) (y v)) = wt y)
    (η : I → F) :
    (∑ y : ∀ v, (D v).Classes, if (fun i => ∑ v, (D v).bit (y v) i) = η then wt y else 0) =
      (∑ y, wt y) / 2 ^ Fintype.card I :=
  weighted_fair_bits (fun v => (D v).pairing) dual (fun i v => (D v).χ i) indep
    (fun v => (D v).move) (fun v => (D v).bit) (fun v => (D v).translate) wt invariant η

end Nilsson.Sign
end
