module

public import Nilsson.FourMainCM
public import Nilsson.FourSharpSplit

/-! # CM normalization from balanced rank-four determinant lines -/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain

open FourSharp.Split
open scoped Classical

variable {L K T J : Type*} [Group L] [Field K] [MulAction L T]
  {C H : Subgroup L}

attribute [local instance] ListData.group ListData.finite

def tests (P : ListData L Kˣ T C) : Subgroup P.M := ⨅ j, (P.χ j).ker

theorem mem_tests (P : ListData L Kˣ T C) (g : P.M) :
    g ∈ tests P ↔ ∀ j, P.χ j g = 1 := by simp [tests]

/-- Length two fixes opposite pairs. Each balanced rank-four
monomial is the determinant character of one of the chosen inputs. -/
structure Balanced (P : ListData L Kˣ T C) (H : Subgroup L) (J : Type*) where
  line : P.M →* (Rows J → Kˣ)
  pair : ∀ g ∈ tests P, ∀ r, line g r * line g (fun j => !(r j)) = 1
  rank4 : ∀ r s t u, (∀ j, sign (r j) + sign (s j) + sign (t j) + sign (u j) = 0) →
    ∃ i, ∀ g, P.χ i g = line g r * line g s * line g t * line g u
  circle : ∀ i z, ∃ h ∈ tests P, P.π h ∈ H ∧ line h = axis i z

variable {P : ListData L Kˣ T C} (B : Balanced P H J)

def Balanced.cm : CM (tests P) K J where
  line := B.line.comp (tests P).subtype
  H := H.comap (P.π.comp (tests P).subtype)
  pair g := B.pair _ g.property
  four g r s t u hs := by
    obtain ⟨i,hi⟩ := B.rank4 r s (fun j => !(t j)) (fun j => !(u j)) (by
      intro j
      have ht (x : Bool) : sign (!x) = -sign x := by cases x <;> simp [sign]
      rw [ht,ht]
      have := hs j
      omega)
    have h := (mem_tests P g.val).mp g.property i
    rw [hi,← inv_eq_of_mul_eq_one_right (B.pair _ g.property t),
      ← inv_eq_of_mul_eq_one_right (B.pair _ g.property u),
      mul_assoc (B.line _ r * _),← mul_inv] at h
    exact mul_inv_eq_one.mp h
  circle i z := by
    obtain ⟨h,hh,ht,he⟩ := B.circle i z
    exact ⟨⟨h,hh⟩,ht,he⟩

/-- Construct the companion data of Theorem splitonly without a
normalization input. Each CM determinant is a product of the
listed eigenline actions. -/
def Balanced.companions [IsAlgClosed K] [Fintype J] [Nonempty J]
    (B : Balanced P H J) (I : Type) (det : I → L →* Kˣ)
    (classical : ∀ g, (∀ i, det i g = 1) → g ∈ ⁅C,C⁆)
    (cm : I → P.M →* Kˣ) (split : I → P.J)
    (factors : ∀ g i, P.χ (split i) g = det i (P.π g) * cm i g)
    (eigenlines : ∀ i, ∃ (d : ℕ) (r : Fin d → Rows J), ∀ g, cm i g = ∏ j, B.line g (r j)) :
    Companions P H where
  I := I
  det := det
  classical := classical
  cm := cm
  split := split
  factors := factors
  normalize g hg := by
    let x : tests P := ⟨g,(mem_tests P g).mpr hg⟩
    obtain ⟨h,hh,he⟩ := B.cm.normalize x
    unfold CM.trivial at he
    rw [map_mul,map_inv,inv_mul_eq_one] at he
    have eq : B.line h.val = B.line g := he
    refine ⟨h.val,hh,(mem_tests P _).mp h.property,fun i => ?_⟩
    obtain ⟨d,r,e⟩ := eigenlines i
    rw [e,e,eq]

end Nilsson.FourMain

#print axioms Nilsson.FourMain.Balanced.cm
#print axioms Nilsson.FourMain.Balanced.companions
