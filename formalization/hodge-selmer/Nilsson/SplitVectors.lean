module

public import Nilsson.SplitTransitive
import Mathlib.Tactic.Ring

/-! Exact numbers of first and second vectors of a totally
isotropic frame in the split four-dimensional space. -/

@[expose] public section
noncomputable section
namespace Nilsson.Split
open Module
open scoped Classical

variable {k : Type*} [Field k]

abbrev NZ (k : Type*) [Field k] := {a : k // a ≠ 0}

theorem nz_count (k : Type*) [Field k] [Finite k] : Nat.card (NZ k) = Nat.card k - 1 := by
  let := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Set.card_ne_eq (0 : k)

theorem adjacent_count [Finite k] (odd : (2 : k) ≠ 0) :
    Nat.card {x : V k // Adjacent x} = 2 * Nat.card k * (Nat.card k - 1) := by
  let m : (k × NZ k) ⊕ (k × NZ k) → {x : V k // Adjacent x}
    | .inl (a,b) => ⟨((a,b.val),(0,0)),(adjacent_iff odd _).mpr
        ⟨rfl,mul_zero _,Or.inl b.property⟩⟩
    | .inr (a,d) => ⟨((a,0),(0,d.val)),(adjacent_iff odd _).mpr
        ⟨rfl,zero_mul _,Or.inr d.property⟩⟩
  have hi : Function.Injective m := by
    rintro (⟨a,b⟩|⟨a,d⟩) (⟨a',b'⟩|⟨a',d'⟩) he <;>
      simp only [m,Subtype.mk.injEq,Prod.mk.injEq] at he
    · exact congrArg Sum.inl (Prod.ext he.1.1 (Subtype.ext he.1.2))
    · exact (b.property he.1.2).elim
    · exact (d.property he.2.2).elim
    exact congrArg Sum.inr (Prod.ext he.1.1 (Subtype.ext he.2.2))
  have hs : Function.Surjective m := by
    rintro ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,hx⟩
    obtain ⟨hc,he,hne⟩ := (adjacent_iff odd _).mp hx
    change c = 0 at hc
    change b*d = 0 at he
    change b ≠ 0 ∨ d ≠ 0 at hne
    subst c
    rcases hne with hb|hd
    · have h := (mul_eq_zero.mp he).resolve_left hb
      subst d
      exact ⟨.inl (a,⟨b,hb⟩),rfl⟩
    have h := (mul_eq_zero.mp he).resolve_right hd
    subst b
    exact ⟨.inr (a,⟨d,hd⟩),rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective m ⟨hi,hs⟩),Nat.card_sum,
    Nat.card_prod,nz_count]
  ring

theorem null_count [Finite k] (odd : (2 : k) ≠ 0) :
    Nat.card {x : V k // Null x} = (Nat.card k - 1) * (Nat.card k + 1)^2 := by
  let m : (NZ k × k × k) ⊕ NZ k ⊕ {x : V k // Adjacent x} → {x : V k // Null x}
    | .inl (c,b,d) => ⟨((-(b*d)/c.val,b),(c.val,d)),by
        refine ⟨fun h => c.property (congrArg (fun x : V k => x.2.1) h),?_⟩
        rw [self_iff odd]
        exact (congrArg (· + b*d) (div_mul_cancel₀ (-(b*d)) c.property)).trans (neg_add_cancel _)⟩
    | .inr (.inl a) => ⟨((a.val,0),(0,0)),by
        refine ⟨fun h => a.property (congrArg (fun x : V k => x.1.1) h),?_⟩
        simp [pair]⟩
    | .inr (.inr x) => ⟨x.val,fun h => x.property.2.2 0 (h.trans (zero_smul _ _).symm),
        x.property.2.1⟩
  have hi : Function.Injective m := by
    rintro (⟨c,b,d⟩|a|x) (⟨c',b',d'⟩|a'|x') he
    all_goals
      have hh := congrArg Subtype.val he
      simp only [m] at hh
    · simp only [Prod.mk.injEq] at hh
      exact congrArg Sum.inl (Prod.ext (Subtype.ext hh.2.1) (Prod.ext hh.1.2 hh.2.2))
    · exact (c.property (congrArg (fun x : V k => x.2.1) hh)).elim
    · exact (c.property ((congrArg (fun x : V k => x.2.1) hh).trans
        ((adjacent_iff odd _).mp x'.property).1)).elim
    · exact (c'.property (congrArg (fun x : V k => x.2.1) hh.symm)).elim
    · have h := Subtype.ext (show a.val = a'.val from congrArg (fun x : V k => x.1.1) hh)
      rw [h]
    · exact (x'.property.2.2 a.val (hh.symm.trans (by ext <;> simp [e]))).elim
    · exact (c'.property ((congrArg (fun x : V k => x.2.1) hh.symm).trans
        ((adjacent_iff odd _).mp x.property).1)).elim
    · exact (x.property.2.2 a'.val (hh.trans (by ext <;> simp [e]))).elim
    rw [show x = x' from Subtype.ext hh]
  have hs : Function.Surjective m := by
    rintro ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,hx⟩
    have he : a*c + b*d = 0 := (self_iff odd _).mp hx.2
    by_cases hc : c = 0
    · subst c
      rw [mul_zero,zero_add] at he
      by_cases h : b ≠ 0 ∨ d ≠ 0
      · exact ⟨.inr (.inr ⟨_,(adjacent_iff odd ((a,b),(0,d))).mpr ⟨rfl,he,h⟩⟩),rfl⟩
      obtain ⟨hb,hd⟩ := not_or.mp h
      have hb0 := not_ne_iff.mp hb
      have hd0 := not_ne_iff.mp hd
      subst b d
      have ha : a ≠ 0 := by rintro rfl; exact hx.1 rfl
      exact ⟨.inr (.inl ⟨a,ha⟩),rfl⟩
    refine ⟨.inl (⟨c,hc⟩,b,d),Subtype.ext ?_⟩
    exact Prod.ext (Prod.ext ((div_eq_iff hc).mpr (eq_neg_of_add_eq_zero_left he).symm) rfl) rfl
  rw [← Nat.card_congr (Equiv.ofBijective m ⟨hi,hs⟩),Nat.card_sum,
    Nat.card_sum,Nat.card_prod,Nat.card_prod,nz_count,adjacent_count odd]
  ring

end Nilsson.Split
end
