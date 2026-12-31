module

public import Nilsson.ShaKummerShapiro

/-! Binary Kummer theory in a finite group of field automorphisms.
Existence of eigenvectors follows from Dedekind independence. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase

structure Kummer (Γ L : Type*) [Group Γ] [Field L] where
  R : Γ → L ≃+* L
  mul : ∀ g h t, R (g*h) t = R g (R h t)
  inj : Function.Injective R
  odd : (-1 : L) ≠ 1

namespace Kummer
open Finset
open scoped Classical

variable {Γ L : Type*} [Group Γ] [Field L] (K : Kummer Γ L)

def sign (L : Type*) [Field L] (c : F) : L := if c = 0 then 1 else -1

theorem sign_zero : sign L 0 = 1 := ite_eq_left rfl

theorem sign_one : sign L 1 = -1 := ite_eq_right one_ne_zero

theorem sign_ne (a : F) : sign L a ≠ 0 := by
  unfold sign
  split <;> simp

theorem sign_add (a b : F) : sign L (a+b) = sign L a * sign L b := by
  have hc : ∀ a : F, a = 0 ∨ a = 1 := by decide
  rcases hc a with rfl | rfl <;> rcases hc b with rfl | rfl <;>
    simp only [zero_add,add_zero,ZModModule.add_self,sign_zero,sign_one,one_mul,mul_one,
      neg_mul_neg]

theorem sign_sq (a : F) : sign L a * sign L a = 1 := by
  rw [← sign_add,ZModModule.add_self,sign_zero]

theorem sign_inj (hn : (-1 : L) ≠ 1) : Function.Injective (sign L) := by
  have hc : ∀ a : F, a = 0 ∨ a = 1 := by decide
  intro a b hab
  rcases hc a with rfl | rfl <;> rcases hc b with rfl | rfl <;>
    simp only [sign_zero,sign_one,hn,Ne.symm hn] at hab <;> trivial

theorem sign_map (g : Γ) (a : F) : K.R g (sign L a) = sign L a := by
  unfold sign
  split <;> simp

def restrict (H : Subgroup Γ) : Kummer H L where
  R g := K.R g.val
  mul g h t := K.mul g.val h.val t
  inj _ _ he := Subtype.ext (K.inj he)
  odd := K.odd

theorem eigen [Fintype Γ] (χ : Γ → F) (hχ : Character χ) :
    ∃ w : L, w ≠ 0 ∧ ∀ g, K.R g w = sign L (χ g) * w := by
  let ψ : Γ → L →* L := fun g => (K.R g).toRingHom.toMonoidHom
  have inj : Function.Injective ψ := fun g h he => K.inj
    (RingEquiv.ext fun t => DFunLike.congr_fun he t)
  have hi := (linearIndependent_monoidHom L L).comp ψ inj
  obtain ⟨z,hz⟩ : ∃ z, (∑ h, sign L (χ h) * K.R h z) ≠ 0 := by
    by_contra! h
    apply sign_ne (L := L) (χ 1)
    apply Fintype.linearIndependent_iff.mp hi (fun g => sign L (χ g)) _ 1
    ext z
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
    exact h z
  refine ⟨_,hz,fun g => ?_⟩
  have he := Equiv.sum_comp (Equiv.mulLeft g) (fun h => sign L (χ h) * K.R h z)
  unfold Character at hχ
  simp only [Equiv.coe_mulLeft,hχ,sign_add,K.mul] at he
  conv_rhs => rw [← he]
  simp only [map_sum,map_mul,K.sign_map,mul_sum,← mul_assoc,sign_sq,one_mul]

theorem sign_prod {ι : Type*} (f : ι → F) (s : Finset ι) :
    ∏ i ∈ s, sign L (f i) = sign L (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty,sign_zero]
  | insert i s hi ih => rw [prod_insert hi,sum_insert hi,ih,sign_add]

theorem of_fixed (w : L) (hw : w ≠ 0) (fix : ∀ g, K.R g (w^2) = w^2) :
    ∃ χ : Γ → F, Character χ ∧ ∀ g, K.R g w = sign L (χ g) * w := by
  have he (g : Γ) : ∃ t : F, K.R g w = sign L t * w := by
    have hh := fix g
    rw [map_pow] at hh
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h|h
    · exact ⟨0,by rw [h,sign_zero,one_mul]⟩
    exact ⟨1,by rw [h,sign_one,neg_one_mul]⟩
  choose χ hχ using he
  refine ⟨χ,?_,hχ⟩
  intro g h
  apply sign_inj K.odd
  apply mul_right_cancel₀ hw
  rw [← hχ,K.mul,hχ,map_mul,K.sign_map,hχ,sign_add,mul_assoc,mul_left_comm]

theorem extension (H : Subgroup Γ) (ψ : H → F) (w : L) (hw : w ≠ 0)
    (eig : ∀ g : H, K.R g.val w = sign L (ψ g) * w)
    (c z : L) (hc : ∀ g, K.R g c = c) (hz : ∀ g : H, K.R g.val z = z)
    (he : w^2 = c * z^2) :
    ∃ χ : Γ → F, Character χ ∧ ∀ g : H, ψ g = χ g.val := by
  have hn : z ≠ 0 := by
    rintro rfl
    simp [hw] at he
  have hu : (w/z)^2 = c := by rw [div_pow,he,mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]
  obtain ⟨χ,hχ,hf⟩ := K.of_fixed (w/z) (div_ne_zero hw hn) (fun g => by rw [hu,hc])
  refine ⟨χ,hχ,fun g => ?_⟩
  have hh := hf g.val
  rw [map_div₀,eig,hz,mul_div_assoc] at hh
  exact sign_inj K.odd (mul_right_cancel₀ (div_ne_zero hw hn) hh)

end Kummer
end Nilsson.ShaBase
end
