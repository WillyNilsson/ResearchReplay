module

public import Nilsson.AllDigits
public import Nilsson.Selmer

/-! Joint prescription in the sufficiency argument of thm:allsha.
The groups, residual coordinates and quotient may depend on the sampled bits.
Only strict upper entries in radical columns are varied. -/
@[expose] public section
noncomputable section
namespace Nilsson.Selmer
open Nilsson.Digits Module

structure Plan (I : Type) [LinearOrder I] (q : ℕ) where
  d : I → ℕ
  bound : ∀ i, d i < q
  sorted : Monotone d
  mate : I → I
  swap : ∀ i, mate (mate i) = i
  distinct : ∀ i, mate i ≠ i
  same : ∀ i, d (mate i) = d i

structure Fiber (I : Type) [LinearOrder I] (q : ℕ) where
  G : Type
  R : Type
  C : Type
  H : Type
  [g : AddCommGroup G]
  [r : AddCommGroup R]
  [c : AddCommGroup C]
  [a : AddCommGroup H]
  S : Data I G R C q
  primary : ∀ x : G, ∃ j : ℕ, (2^j : ℕ) • x = 0
  π : G →+ H
  onto : Function.Surjective π
  half : ∀ x, π x = 0 → ∃ z, π z = 0 ∧ (2 : ℕ) • z = x

attribute [local instance] Fiber.g Fiber.r Fiber.c Fiber.a

variable {I : Type} [LinearOrder I] {q : ℕ}

abbrev Plan.Target (P : Plan I q) := ∀ i : {i // i < P.mate i}, ZMod (2^(P.d i + 1))

def Plan.entry (P : Plan I q) (k i : I) := if k = P.mate i then 2^(P.d i) else (0 : ℕ)

abbrev Plan.selected (P : Plan I q) := {ki : I × I // ki.1 < ki.2 ∧ 0 < P.d ki.2}

def Plan.success (P : Plan I q) (Y : Fiber I q) : Prop :=
  Nonempty (Y.G ≃+ (∀ i, ZMod (2^(P.d i + 1)))) ∧
  Nonempty (Y.H ≃+ P.Target × P.Target) ∧ Function.Injective Y.π

theorem Plan.sufficient [Fintype I] (P : Plan I q) (Y : Fiber I q)
    (h : ∀ i k, k < i → Y.S.M k i ≡ P.entry k i [MOD 2^(P.d i + 1)]) :
    P.success Y := by
  let Q : Pattern Y.S.M q :=
    ⟨P.d, P.bound, P.sorted, P.mate, P.swap, P.distinct, P.same, h⟩
  refine ⟨⟨Y.S.entire_group Q Y.primary⟩, ⟨Y.S.sha_double Q Y.primary Y.π Y.onto Y.half⟩, ?_⟩
  intro x y he
  exact sub_eq_zero.mp (Y.S.divisible_zero Q Y.primary (fun z => Y.π z = 0) Y.half
    (x-y) (by rw [map_sub, he, sub_self]))

variable {L : ℕ}

theorem Plan.sufficient_divided [Fintype I] (P : Plan I (L+2)) (Y : Fiber I (L+2))
    (h0 : ∀ i k, k < i → P.d i = 0 → Y.S.M k i ≡ P.entry k i [MOD 2])
    (h : ∀ p : P.selected, Y.S.M p.val.1 p.val.2 ≡
      2 * (P.entry p.val.1 p.val.2 / 2) [MOD 2^(L+2)]) :
    P.success Y := by
  apply P.sufficient Y
  intro i k hki
  by_cases hd : P.d i = 0
  · simpa only [hd, zero_add, pow_one] using h0 i k hki hd
  have he : 2 ∣ P.entry k i := by
    unfold Plan.entry
    split
    · exact dvd_pow_self 2 hd
    exact dvd_zero _
  have hx := h ⟨(k,i), hki, Nat.pos_of_ne_zero hd⟩
  change Y.S.M k i ≡ 2 * (P.entry k i / 2) [MOD 2^(L+2)] at hx
  rw [Nat.mul_div_cancel' he] at hx
  exact hx.of_dvd (pow_dvd_pow _ (P.bound i))

variable {J : Type} [Fintype J] {I' : J → Type} [∀ t, LinearOrder (I' t)]
  [∀ t, Fintype (I' t)]

abbrev Entries (P : ∀ t, Plan (I' t) (L+2)) := Σ t, (P t).selected

def value {B : Type} [DecidableEq B] (L : ℕ) (Q : ℕ → MvPolynomial B ℤ)
    (x : B → ZMod 2) : ZMod (2^(L+1)) :=
  ↑(∑ j ∈ Finset.range (L+1), (2:ℤ)^j *
    MvPolynomial.eval (fun b => ((x b).val : ℤ)) (Q j))

/-- The same bit choice works for all twists, all radical columns and all
earlier rows, including elementary rows. The uniform cutoff depends only
on the number of selected entries and the number of digits. -/
theorem joint_prescription (inverse : TensorInverse) (d L : ℕ) :
    ∃ r : ℕ, ∀ (P : ∀ t, Plan (I' t) (L+2)),
      Fintype.card (Entries P) = d →
      ∀ (B : Type) [Fintype B] [DecidableEq B]
        (Y : (B → ZMod 2) → ∀ t, Fiber (I' t) (L+2))
        (Q : Entries P → ℕ → MvPolynomial B ℤ)
        (hp : ∀ p j, j ≤ L → (Q p j).totalDegree ≤ j+2),
      (∀ a : Entries P → ZMod 2, a ≠ 0 → r < finrank (ZMod 2)
        (LinearMap.range (∑ i, a i • polar
          (BitPoly.of_coordinates (Q i 0) (hp i 0 (Nat.zero_le _)))))) →
      (∀ x t i k, k < i → (P t).d i = 0 →
        (Y x t).S.M k i ≡ (P t).entry k i [MOD 2]) →
      (∀ x t (p : (P t).selected), (Y x t).S.M p.val.1 p.val.2 ≡
        2 * (value L (Q ⟨t,p⟩) x).val [MOD 2^(L+2)]) →
      ∃ x, ∀ t, (P t).success (Y x t) := by
  obtain ⟨r, hr⟩ := digits_polynomial inverse d L
  refine ⟨r, ?_⟩
  intro P hd B _ _ Y Q hp rank h0 h
  let z : Entries P → ZMod (2^(L+1)) :=
    fun p => ↑((P p.1).entry p.2.val.1 p.2.val.2 / 2)
  obtain ⟨x, hx⟩ := hr B _ hd Q hp rank z
  refine ⟨x, fun t => (P t).sufficient_divided (Y x t) (h0 x t) ?_⟩
  intro p
  apply (h x t p).trans
  let u := (P t).entry p.val.1 p.val.2 / 2
  have he : value L (Q ⟨t,p⟩) x = ↑u := hx ⟨t,p⟩
  rw [he, ZMod.val_natCast, pow_succ' 2 (L+1)]
  exact (Nat.mod_modEq u (2^(L+1))).mul_left' 2

end Nilsson.Selmer
