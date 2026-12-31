module

public import Nilsson.BitRegular
public import Nilsson.BitGram
public import Nilsson.BitModel
import Mathlib.Tactic.Ring

/-! Any split self-adjoint operator passing the linear eigenline
test admits an isometric identification with the normalized model. -/

@[expose] public section
noncomputable section
namespace Nilsson.Bit
open Module LinearMap
open scoped Classical

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

abbrev Operator (k : Type*) [Field k] := Module.End k (Split.V k)
abbrev Chart (k E : Type*) [Field k] [Field E] [Algebra k E] :=
  (k × E) ≃ₗ[k] Split.V k

def symmetric (T : Operator k) := ∀ x y, Split.pair (T x) y = Split.pair x (T y)

def realizes (s : Labels k E) (P : Chart k E) (T : Operator k) :=
  ∀ x, T (P x) = P (theta s * x)

def accepts (s : Labels k E) (T : Operator k) :=
  symmetric T ∧ ∃ P : Chart k E, realizes s P T ∧
    IsSquare (delta s * pulled P (1,0) (1,0))

structure Normal (s : Labels k E) (Q : Chart k E) : Prop where
  assoc : ∀ a x y, pulled Q (a*x) y = pulled Q x (a*y)
  test : pulled Q (1,0) (1,0) = delta s

variable [Finite E] (d : finrank k E = 3) (s : Labels k E)
include d

theorem normal_exists (odd : (2 : k) ≠ 0) : ∃ Q : Chart k E, Normal s Q := by
  obtain ⟨l,U,_,he⟩ := split_model d odd s
  have hh (x y : k × E) : pulled U.symm x y = pairing (delta s) l x y := by
    change Split.pair (U.symm x) (U.symm y) = _
    simpa only [LinearEquiv.apply_symm_apply] using (he (U.symm x) (U.symm y)).symm
  refine ⟨U.symm,fun a x y => ?_,?_⟩
  · rw [hh,hh]
    simp only [pairing,Prod.fst_mul,Prod.snd_mul,mul_assoc]
    rw [mul_left_comm a.1,mul_left_comm a.2]
  rw [hh]
  simp [pairing]

theorem compare (Q P : Chart k E) (hq : Normal s Q)
    (T : Operator k) (ht : symmetric T) (hp : realizes s P T)
    (hs : IsSquare (delta s * pulled P (1,0) (1,0))) :
    ∃ u : k × E, ∀ x y, pulled P x y = pulled Q (u*x) (u*y) := by
  have he (x y : k × E) : pulled P (theta s*x) y = pulled P x (theta s*y) := by
    change Split.pair (P (theta s*x)) (P y) = Split.pair (P x) (P (theta s*y))
    rw [← hp,← hp,ht]
  obtain ⟨a,ha⟩ := represent Q (pulled P 1)
  have hm (x y : k × E) : pulled P x y = pulled Q (a*x) y := by
    rw [selfadjoint d s _ he,← ha,mul_comm a,hq.assoc]
  have hline : pulled P (1,0) (1,0) = a.1 * delta s := by
    have hh : a * (1,0) = a.1 • ((1,0) : k × E) := by ext <;> simp
    rw [hm,hh,map_smul,LinearMap.smul_apply,smul_eq_mul,hq.test]
  have hsa : IsSquare a.1 := by
    obtain ⟨b,hb⟩ := hs
    refine ⟨b / delta s,?_⟩
    rw [← pow_two,div_pow,pow_two b,← hb,hline,← mul_assoc,mul_comm (delta s) a.1,
      mul_assoc a.1,← pow_two,mul_div_cancel_right₀ _ (pow_ne_zero _ (delta_ne d s))]
  obtain ⟨u,hu⟩ := normalized_squares d P Q a hm hsa
  exact ⟨u,fun x y => by rw [hm,← hu,mul_assoc,hq.assoc]⟩

theorem normalize (Q : Chart k E) (hq : Normal s Q) (T : Operator k)
    (ht : accepts s T) :
    ∃ P : Chart k E, (∀ x y, pulled P x y = pulled Q x y) ∧ realizes s P T := by
  obtain ⟨sym,P,hp,hs⟩ := ht
  obtain ⟨u,hu⟩ := compare d s Q P hq T sym hp hs
  let m := Algebra.lmul k (k × E) u
  have hi : Function.Injective m := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro x hx
    apply (Submodule.mem_bot k).mpr
    apply pulled_left P
    intro y
    rw [hu,show u*x = 0 from LinearMap.mem_ker.mp hx,map_zero,LinearMap.zero_apply]
  let U := LinearEquiv.ofBijective m ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  refine ⟨U.symm.trans P,fun x y => ?_,fun x => ?_⟩
  · change pulled P (U.symm x) (U.symm y) = _
    rw [hu,show u * U.symm x = x from U.apply_symm_apply x,
      show u * U.symm y = y from U.apply_symm_apply y]
  change T (P (U.symm x)) = P (U.symm _)
  rw [hp]
  apply congrArg P
  apply U.injective
  rw [U.apply_symm_apply]
  change u * (theta s * U.symm x) = _
  rw [mul_left_comm,show u * U.symm x = x from U.apply_symm_apply x]

end Nilsson.Bit
end
