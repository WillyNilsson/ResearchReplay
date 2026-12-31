module

public import Nilsson.BitDecompose
public import Nilsson.BitRoot

/-! Intrinsic characteristic-polynomial criterion for the orbit count. -/

@[expose] public section
noncomputable section
namespace Nilsson.Bit
open Module Polynomial
open scoped Classical

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

def test (T : Operator k) := symmetric T ∧
  ∃ (t : k) (p : k[X]), p.Monic ∧ Irreducible p ∧ p.natDegree = 3 ∧
    T.charpoly = (X-C t)*p ∧
      ∃ (z : Split.V k), z ≠ 0 ∧ T z = t • z ∧
        IsSquare (T.charpoly.derivative.eval t * Split.pair z z)

theorem criterion [Finite E] (d : finrank k E = 3) (T : Operator k) :
    Accepted E T ↔ test T := by
  constructor
  · rintro ⟨s,sym,P,hp,hs⟩
    have hc := operator_charpoly d s P T hp
    refine ⟨sym,s.1,minpoly k s.2.val,minpoly.monic (IsIntegral.of_finite _ _),
      irreducible s,cubic d s,hc,P (1,0),?_,?_,?_⟩
    · intro he
      have hh := P.injective (he.trans P.map_zero.symm)
      exact one_ne_zero (show (1 : k) = 0 from congrArg Prod.fst hh)
    · rw [hp,← map_smul]
      apply congrArg P
      ext <;> simp [theta]
    rw [hc,derivative]
    exact hs
  rintro ⟨sym,t,p,mon,irr,deg,h,z,ne,hz,hs⟩
  obtain ⟨s,rfl,rfl⟩ := label_exists d t p mon irr deg
  change T.charpoly = poly s at h
  obtain ⟨P,hp,he⟩ := decompose d s T h z ne hz
  refine ⟨s,sym,P,hp,?_⟩
  rw [h,derivative,← he] at hs
  exact hs

theorem operator_count [Finite k] (odd : (2 : k) ≠ 0) :
    6 * Nat.card {T : Operator k // test T} =
      Nat.card k ^ 4 * (Nat.card k ^ 2 - 1)^3 := by
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  let L := FiniteField.Extension k (ringChar k) 3
  have d : finrank k L = 3 := FiniteField.finrank_extension k (ringChar k) 3
  have he : Accepted (k := k) L = test (k := k) := funext fun T => propext (criterion d T)
  rw [← he]
  exact count d odd

end Nilsson.Bit
end
