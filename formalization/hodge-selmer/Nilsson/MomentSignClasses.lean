module

public import Nilsson.MomentSignMass
public import Nilsson.MomentSignEven
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# The scalar quotient classifies the oriented lifts

At fixed y the connecting-image quotient identifies precisely the
coboundary-equivalent representatives. For any cohomologous projection
the correction differs by an explicit coboundary and a character.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Sign

namespace Local
variable {I : Type*} (D : Local I)

/-- A translated oriented cocycle, before passage to classes. -/
def representative (t : D.H) (g : D.G) := (D.γ g + t.val g, D.y g)

theorem is_cocycle (t : D.H) (g h : D.G) :
    D.representative t (g*h) =
      D.representative t g + D.R.oriented D.x g (D.representative t h) :=
  (D.R.oriented_cocycle_iff D.x D.y (D.γ + t.val)).mpr
    ⟨D.hy,D.R.shift_lift D.lift (D.characters t)⟩ g h

/-- Two scalar translates represent the same lift class exactly when
their oriented cocycles differ by the coboundary of an element (c,b). -/
theorem class_iff (s t : D.H) :
    D.connecting.mkQ s = D.connecting.mkQ t ↔
      ∃ p : F × D.M, ∀ g, D.representative s g - D.representative t g =
        D.R.oriented D.x g p - p := by
  change (Submodule.Quotient.mk s : D.Classes) = Submodule.Quotient.mk t ↔ _
  rw [Submodule.Quotient.eq]
  constructor
  · rintro ⟨b,hb,he⟩
    have H : D.R.right D.x b = s.val - t.val := he
    refine ⟨(0,b),fun g => ?_⟩
    apply Prod.ext
    · simp [representative,Coeff.oriented,H]
    · simp [representative,Coeff.oriented,hb g]
  rintro ⟨p,hp⟩
  have hb : p.2 ∈ D.R.invariants := by
    intro g
    have H := congrArg Prod.snd (hp g)
    simpa [representative,Coeff.oriented,sub_eq_zero] using H.symm
  refine ⟨p.2,hb,?_⟩
  change D.R.right D.x p.2 = s.val - t.val
  funext g
  have H := congrArg Prod.fst (hp g)
  simpa [representative,Coeff.oriented] using H.symm

/-- If the projection is changed by a coboundary, the discrepancy left
after the predicted correction is a genuine scalar character. -/
theorem discrepancy {y' : D.G → D.M} {γ' : D.G → F} (b : D.M)
    (hy : y' = D.y + D.R.delta b) (hγ : D.R.Lift D.x y' γ') :
    Character (γ' - (D.γ - D.R.right D.x b)) := by
  have h := D.R.second_lift D.lift D.hx b
  rw [hy] at hγ
  have he : d γ' = d (D.γ - D.R.right D.x b) := Eq.trans hγ (Eq.symm h)
  intro g k
  have H := congrFun (congrFun he g) k
  simp only [d,Pi.sub_apply] at H ⊢
  linear_combination -H

/-- For admissible corrections every lift occurs. Membership of the
discrepancy in H is the continuity or ramification condition. -/
theorem exhausts {y' : D.G → D.M} {γ' : D.G → F} (b : D.M)
    (hy : y' = D.y + D.R.delta b) (hγ : D.R.Lift D.x y' γ')
    (hadm : Character (γ' - (D.γ - D.R.right D.x b)) →
      γ' - (D.γ - D.R.right D.x b) ∈ D.H) :
    ∃ t : D.H, ∀ g, (γ' g,y' g) - D.representative t g =
      D.R.oriented D.x g (0,b) - (0,b) := by
  let t : D.H := ⟨_,hadm (D.discrepancy b hy hγ)⟩
  refine ⟨t, fun g => ?_⟩
  apply Prod.ext
  · simp only [Prod.fst_sub,representative,t,Pi.sub_apply,Coeff.oriented,zero_add,sub_zero]
    rw [show γ' g - (D.γ g + (γ' g - (D.γ g - D.R.right D.x b g))) =
      -D.R.right D.x b g by abel, CharTwo.neg_eq]
  · simp [representative,hy,Coeff.oriented,Coeff.delta]

end Local
end Nilsson.Sign
end
