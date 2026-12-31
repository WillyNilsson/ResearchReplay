module

public import Nilsson.BitCubic

/-! The two signs on the two field factors are independent. -/

@[expose] public section
noncomputable section
namespace Nilsson.Bit

abbrev Signs (A : Type*) [Monoid A] := {w : A // w*w = 1}

variable {k E : Type*} [Field k] [Field E]

theorem sign_count (odd : (2 : k) ≠ 0) : Nat.card (Signs k) = 2 := by
  have hn : (-1 : k) ≠ 1 := by
    intro he
    apply odd
    rw [← one_add_one_eq_two]
    exact (congrArg (· + 1) he.symm).trans (neg_add_cancel _)
  let f : Bool → Signs k
    | true => ⟨1,mul_one _⟩
    | false => ⟨-1,by simp⟩
  have hi : Function.Injective f := by
    intro b c h
    cases b <;> cases c
    · rfl
    · exact (hn (congrArg Subtype.val h)).elim
    · exact (hn (congrArg Subtype.val h.symm)).elim
    rfl
  have hs : Function.Surjective f := by
    intro x
    have hh : x.val ^ 2 = 1 ^ 2 := by rw [pow_two,x.property,one_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h|h
    · exact ⟨true,Subtype.ext h.symm⟩
    exact ⟨false,Subtype.ext h.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩),Nat.card_eq_fintype_card]
  rfl

def signsProd : Signs (k × E) ≃ Signs k × Signs E where
  toFun w := (⟨w.val.1,congrArg Prod.fst w.property⟩,
    ⟨w.val.2,congrArg Prod.snd w.property⟩)
  invFun v := ⟨(v.1.val,v.2.val),Prod.ext v.1.property v.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem signs_count [Algebra k E] (odd : (2 : k) ≠ 0) : Nat.card (Signs (k × E)) = 4 := by
  have he : (2 : E) ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero_iff (algebraMap k E)
      (algebraMap k E).injective).mpr odd
  rw [Nat.card_congr signsProd,Nat.card_prod,sign_count odd,sign_count he]

def signAction [Algebra k E] (u : Signs (k × E)) : (k × E) ≃ₗ[k] (k × E) where
  toLinearMap := Algebra.lmul k (k × E) u.val
  invFun x := u.val * x
  left_inv x := by
    change u.val * (u.val * x) = _
    rw [← mul_assoc,u.property,one_mul]
  right_inv x := by
    change u.val * (u.val * x) = _
    rw [← mul_assoc,u.property,one_mul]

end Nilsson.Bit
end
