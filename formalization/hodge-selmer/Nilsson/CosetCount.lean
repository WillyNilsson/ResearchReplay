module

public import Nilsson.PreCutSites
import Mathlib.Algebra.BigOperators.Intervals

/-!
The finite number of alternating controls depends only on the jointly
chosen old dimensions. A single section with success in each coset
gives a dimension-only proportion bound for all the auxiliary bits.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian

open Obstruction Weighted Module
open scoped Classical

variable {V J B : Type} [AddCommGroup V] [Module F V] [Fintype V] [Fintype J] [Fintype B]
  {d : ℕ}

abbrev Slots (n : ℕ) := Σ i : Fin n, Fin i.val

theorem slots_card (n : ℕ) : Fintype.card (Slots n) = n.choose 2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i),Finset.sum_range_id,Nat.choose_two_right]

def encode (b : Basis (Fin d) F V) (A : AltSpace V) (p : Slots d) :=
  A.val (b ⟨p.2.val,p.2.isLt.trans p.1.isLt⟩) (b p.1)

omit [Fintype V] in
theorem alt_swap (A : AltSpace V) (x y : V) : A.val x y = A.val y x := by
  have he := A.property (x+y)
  simp only [map_add,LinearMap.add_apply,A.property x,A.property y,zero_add,add_zero] at he
  exact add_left_cancel (he.trans (twice _).symm)

omit [Fintype V] in
theorem encode_bijective (b : Basis (Fin d) F V) : Function.Bijective (encode b) := by
  constructor
  · intro A T h
    have e (i k : Fin d) (hk : k < i) : A.val (b k) (b i) = T.val (b k) (b i) :=
      congrFun h ⟨i,⟨k.val,hk⟩⟩
    apply Subtype.ext
    apply b.ext
    intro k
    apply b.ext
    intro i
    rcases lt_trichotomy k i with hki|rfl|hik
    · exact e i k hki
    · rw [A.property,T.property]
    rw [alt_swap A,alt_swap T,e k i hik]
  intro u
  let a := fun k i : Fin d => if h : k < i then u ⟨i,⟨k.val,h⟩⟩ else 0
  obtain ⟨A,hA⟩ := extend_upper b b.linearIndependent a
  refine ⟨A,funext fun p => ?_⟩
  let k : Fin d := ⟨p.2.val,p.2.isLt.trans p.1.isLt⟩
  have hk : k < p.1 := p.2.isLt
  change A.val (b k) (b p.1) = _
  rw [hA _ _ hk]
  unfold a
  rw [dite_eq_left hk]

theorem alt_card (V : Type) [AddCommGroup V] [Module F V] [Fintype V] :
    Nat.card ↥(AltSpace V) = 2^((finrank F V).choose 2) := by
  rw [Nat.card_congr (Equiv.ofBijective _ (encode_bijective (Module.finBasis F V))),
    Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card,slots_card]

theorem controls_card (W : J → Type) [∀ t, AddCommGroup (W t)] [∀ t, Module F (W t)]
    [∀ t, Fintype (W t)] :
    Nat.card (Controls W) = 2^(∑ t, (finrank F (W t)).choose 2) := by
  let _ : ∀ t, Fintype ↥(AltSpace (W t)) := fun t =>
    Fintype.ofEquiv _ (Equiv.ofBijective _ (encode_bijective (Module.finBasis F (W t)))).symm
  rw [Nat.card_eq_fintype_card,Fintype.card_pi,Finset.prod_congr rfl
    (fun t _ => (Nat.card_eq_fintype_card.symm.trans (alt_card (W t)))),Finset.prod_pow_eq_pow_sum]


theorem coset_count (W : J → Type) [∀ t, AddCommGroup (W t)] [∀ t, Module F (W t)]
    [∀ t, Fintype (W t)] (f : Controls W →ₗ[F] Bits B) (ok : Bits B → Prop)
    (h : ∀ c, ∃ A, ok (c + f A)) :
    2^Fintype.card B ≤ 2^(∑ t, (finrank F (W t)).choose 2) * Nat.card {c // ok c} := by
  let _ : ∀ t, Fintype ↥(AltSpace (W t)) := fun t =>
    Fintype.ofEquiv _ (Equiv.ofBijective _ (encode_bijective (Module.finBasis F (W t)))).symm
  choose A hA using h
  let e : Bits B → Controls W × {c // ok c} := fun c => ⟨A c,⟨c + f (A c),hA c⟩⟩
  have he : Function.Injective e := by
    intro x y he
    have ha : A x = A y := congrArg Prod.fst he
    have hs : x + f (A x) = y + f (A y) := congrArg (fun z => z.2.val) he
    rw [ha] at hs
    exact add_right_cancel hs
  have hc := Nat.card_le_card_of_injective e he
  rw [Nat.card_prod,controls_card,Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card] at hc
  exact hc

end Nilsson.Hessian
