module

public import Nilsson.BinarySpectrum
public import Nilsson.EffectiveSigns
public import Nilsson.EffectiveLength

/-!
# Sharpness family for the elliptic Fourier bound

Coordinates in the second half are linear functionals, so no choice
of a basis or identification with the dual is needed. The sign of
the common factor −1 is an independent bit of the argument.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Effective.Bent

open Module Finset Sampling.Binary
open scoped Classical

variable (B : Type*) [AddCommGroup B] [Module F B]

abbrev Labels := B × Dual F B
abbrev Group := F × Dual F B × B

def character (x : Labels B) (g : Group B) :=
  sign (g.1 + g.2.1 x.1 + x.2 g.2.2)

theorem sign_inj : Function.Injective sign := by
  intro x y he
  have two : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases two x with rfl|rfl <;> rcases two y with rfl|rfl <;> norm_num [sign] at *

def table : Signs (Labels B) (Group B) where
  ε := character B
  sign := fun i g => by unfold character Sampling.Binary.sign; split <;> simp
  add := by
    rintro ⟨x,l⟩ ⟨c,u,v⟩ ⟨c',u',v'⟩
    simp only [character,Prod.fst_add,Prod.snd_add,LinearMap.add_apply,map_add]
    rw [← sign_add]
    congr 1
    abel
  distinct := by
    rintro ⟨x,l⟩ ⟨y,k⟩ h
    apply Prod.ext
    · change x = y
      apply sub_eq_zero.mp
      apply (Module.forall_dual_apply_eq_zero_iff F _).mp
      intro u
      rw [map_sub,sub_eq_zero]
      simpa [character] using sign_inj (congrFun h (0,u,0))
    · change l = k
      ext v
      simpa [character] using sign_inj (congrFun h (0,0,v))

def weights (x : Labels B) : ℤ := if x.2 x.1 = 0 then 1 else -1

variable [Fintype B] [Fintype (Dual F B)]

theorem transform (g : Group B) :
    (table B).exponent (fun i => (weights B i : ℝ)) g =
      (Fintype.card B:ℝ) * sign (g.1 + g.2.1 g.2.2) := by
  have hs (x : B) (l : Dual F B) : (weights B (x,l):ℝ) = sign (l x) := by
    simp [weights,sign]
  rw [Signs.exponent,Fintype.sum_prod_type]
  calc
    _ = ∑ x, sign (g.1 + g.2.1 x) * ∑ l : Dual F B, sign (l x) * sign (l g.2.2) := by
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      apply sum_congr rfl
      intro l _
      rw [hs]
      change _ * sign (g.1 + g.2.1 x + l g.2.2) = _
      rw [sign_add, mul_left_comm]
    _ = _ := by simp [diagonal,mul_comm]

theorem sharp :
    length (elliptic (Labels B)) (weights B) = Fintype.card B ^ 2 ∧
    (table B).level (fun i => (weights B i : ℝ)) = (Fintype.card B:ℝ) := by
  constructor
  · have hm (i : Labels B) : (weights B i).natAbs = 1 := by unfold weights; split <;> rfl
    rw [elliptic_length,mass]
    simp [hm,Labels,card_dual,sq]
  obtain ⟨g,hg⟩ := (table B).attained (fun i => (weights B i : ℝ))
  rw [hg,transform,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  unfold sign
  split <;> simp

local instance (a : ℕ) : Fintype (Dual F (Fin a → F)) :=
  Fintype.ofInjective (fun l : Dual F (Fin a → F) => fun v => l v)
    (fun _ _ h => LinearMap.ext (congrFun h))

theorem powers (a : ℕ) :
    Fintype.card (Labels (Fin a → F)) = 4^a ∧
    length (elliptic (Labels (Fin a → F))) (weights (Fin a → F)) = 4^a ∧
    (table (Fin a → F)).level (fun i => (weights (Fin a → F) i : ℝ)) = (2:ℝ)^a := by
  have he : Fintype.card (Fin a → F) = 2^a := by
    simp [F,ZMod.card]
  have hp : (2^a : ℕ)^2 = 4^a := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  have h := sharp (Fin a → F)
  rw [he,hp,Nat.cast_pow,Nat.cast_ofNat] at h
  exact ⟨by unfold Labels; rw [Fintype.card_prod,card_dual,← sq,he,hp],h⟩

end Nilsson.Effective.Bent

#print axioms Nilsson.Effective.Bent.transform
#print axioms Nilsson.Effective.Bent.powers
