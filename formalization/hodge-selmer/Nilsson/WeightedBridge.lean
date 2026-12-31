module

public import Nilsson.Weighted
public import Nilsson.Joint
import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic.Ring

/-!
# From the twice-scaled obstruction to the polynomial prescription

Here `M` is the natural representative of the matrix entry as in
`Selmer.Data`. The output of elimination and testing is `2*M`.
A selected entry has even `M`; dividing the tested entry by four
then produces the polynomial input to `Selmer.joint_prescription`.
-/

public section
noncomputable section

namespace Nilsson.Weighted
open MvPolynomial
variable {B : Type} [Fintype B] [DecidableEq B]

/-- An affine integer polynomial on the lifted bits is recovered by its
values at the origin and the coordinate vectors. -/
theorem affine_bits (p : MvPolynomial B ℤ) (hp : p.totalDegree ≤ 1) (x : Bits B) :
    eval (liftBits x) p = eval (liftBits 0) p +
      ∑ i, (eval (liftBits (Pi.single i 1)) p - eval (liftBits 0) p) * liftBits x i := by
  let affine (q : MvPolynomial B ℤ) :=
    eval (liftBits x) q = eval (liftBits 0) q +
      ∑ i, (eval (liftBits (Pi.single i 1)) q - eval (liftBits 0) q) * liftBits x i
  have hm (m : B →₀ ℕ) (h : m ∈ p.support) : affine (monomial m (p.coeff m)) := by
    by_cases hz : m = 0
    · simp [affine, hz]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (show (m : B → ℕ) ≠ 0 from
      fun h => hz (Finsupp.ext (congrFun h)))
    have he : Finsupp.single i 1 = m := by
      have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hi)
      by_contra hn
      have hlt := Finsupp.degree_strictMono (lt_of_le_of_ne hle hn)
      rw [Finsupp.degree_single] at hlt
      exact hlt.not_ge ((le_totalDegree h).trans hp)
    rw [← he]
    simp [affine, eval_monomial, Finsupp.prod_single_index, liftBits, Pi.single_apply,
      apply_ite ZMod.val, mul_ite, ite_mul, show (ZMod.cast (1 : ZMod 2) : ℤ) = 1 by rfl]
  have hs (s : Finset (B →₀ ℕ)) (hs : s ⊆ p.support) :
      affine (∑ m ∈ s, monomial m (p.coeff m)) := by
    induction s using Finset.induction_on with
    | empty => simp [affine]
    | insert m s h ih =>
      have h₁ := hm m (hs (Finset.mem_insert_self _ _))
      have h₂ := ih (Finset.subset_insert _ _ |>.trans hs)
      unfold affine at *
      rw [Finset.sum_insert h]
      simp only [map_add, add_sub_add_comm, add_mul, Finset.sum_add_distrib]
      rw [h₁, h₂]
      ring
  exact p.as_sum.symm ▸ hs p.support (by rfl)

/-- Extract an affine multiple of four by integer interpolation. -/
theorem affine_div_four (p : MvPolynomial B ℤ) (hp : p.totalDegree ≤ 1)
    (h : ∀ x : Bits B, (4 : ℤ) ∣ eval (liftBits x) p) :
    ∃ q : MvPolynomial B ℤ, q.totalDegree ≤ 1 ∧
      ∀ x, eval (liftBits x) p = 4 * eval (liftBits x) q := by
  obtain ⟨a, ha⟩ := h 0
  choose b hb using fun i : B => h (Pi.single i 1)
  refine ⟨C a + ∑ i, C (b i - a) * X i, ?_, ?_⟩
  · apply (totalDegree_add _ _).trans
    simp only [totalDegree_C, zero_le, max_le_iff, true_and]
    apply (totalDegree_finsetSum _ _).trans
    apply Finset.sup_le
    intro i _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X, zero_add])
  intro x
  rw [affine_bits p hp x, ha, map_add, eval_C, map_sum, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hb, map_mul, eval_C, eval_X]
  ring

/-- If the output vanishes modulo four, divide its weighted expansion
by four to get degrees at most `j+2` at precision `n+1`. -/
theorem Good.divide_four {n : ℕ} {f : Bits B → R (n+3)}
    (hf : Good f) (h : ∀ x, (4 : R (n+3)) ∣ f x) :
    ∃ Q : ℕ → MvPolynomial B ℤ, (∀ j, j ≤ n → (Q j).totalDegree ≤ j+2) ∧
      ∀ x, f x = 4 * (↑(∑ j ∈ Finset.range (n+1),
        (2 : ℤ)^j * eval (liftBits x) (Q j)) : R (n+3)) := by
  obtain ⟨P, hp, ef⟩ := hf
  let p := P 0 + C 2 * P 1
  have hd : p.totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le ((hp 0 (by omega)).trans (by omega)) ?_)
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    exact hp 1 (by omega)
  let tail (x : Bits B) := ∑ j ∈ Finset.range (n+1), term (n+3) j (P (j+2)) x
  have he (x : Bits B) :
      f x = 4 * tail x + (↑(eval (liftBits x) p) : R (n+3)) := by
    rw [ef, Finset.sum_range_succ', Finset.sum_range_succ']
    have shift : (∑ j ∈ Finset.range (n+1), term (n+3) (j+2) (P (j+2)) x) = 4 * tail x := by
      unfold tail
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [term, pow_add]
      ring
    rw [shift]
    simp only [p, term, map_mul, map_add, eval_C, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    ring
  have h4 (x : Bits B) : (4 : ℤ) ∣ eval (liftBits x) p := by
    have hu : (4 : ℕ) ∣ 2^(n+3) := by
      exact pow_dvd_pow 2 (show 2 ≤ n+3 by omega)
    let π : R (n+3) →+* ZMod 4 := ZMod.castHom hu _
    obtain ⟨y, hy⟩ := h x
    have hx := congrArg π (hy.symm.trans (he x))
    simp only [map_mul, map_ofNat, map_add, map_intCast, show (4 : ZMod 4) = 0 by decide,
      zero_mul, zero_add] at hx
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hx.symm
  obtain ⟨q, hq, eq⟩ := affine_div_four p hd h4
  let Q (j : ℕ) := P (j+2) + if j = 0 then q else 0
  refine ⟨Q, ?_, ?_⟩
  · intro j hj
    unfold Q
    apply (totalDegree_add _ _).trans
    refine max_le (hp (j+2) (by omega)) ?_
    split
    · exact hq.trans (by omega)
    · simp
  intro x
  rw [he, eq, Int.cast_mul, Int.cast_ofNat, ← mul_add]
  congr 1
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Q, map_add, Int.cast_add,
    mul_add, Finset.sum_add_distrib, tail, term]
  congr 1
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr n.zero_lt_succ)]
  · simp
  · intro j _ hj
    simp [hj]

/-- The selected entry satisfies the exact congruence required by
`Selmer.joint_prescription`, and the lowest polynomial computes the
actual reduction of `M/2`. -/
theorem selected_entry {n : ℕ} (M : Bits B → ℕ)
    (hf : Good (fun x => (↑(2 * M x) : R (n+3))))
    (he : ∀ x, 2 ∣ M x) :
    ∃ Q : ℕ → MvPolynomial B ℤ, (∀ j, j ≤ n → (Q j).totalDegree ≤ j+2) ∧
      (∀ x, M x ≡ 2 * (Selmer.value n Q x).val [MOD 2^(n+2)]) ∧
      ∀ x, (↑(M x / 2) : ZMod 2) = ↑(eval (liftBits x) (Q 0)) := by
  have h4 (x : Bits B) : 2 * M x = 4 * (M x / 2) := by
    have := Nat.mul_div_cancel' (he x)
    omega
  obtain ⟨Q, hq, eq⟩ := hf.divide_four (fun x => by
    rw [h4, Nat.cast_mul, Nat.cast_ofNat]; exact dvd_mul_right _ _)
  have reduceQ (x : Bits B) : (↑(M x / 2) : R (n+1)) = Selmer.value n Q x := by
    let r : ℤ := ∑ j ∈ Finset.range (n+1), (2 : ℤ)^j * eval (liftBits x) (Q j)
    have h : ((4 : ℤ) * ↑(M x / 2) : ℤ) ≡ 4 * r [ZMOD ↑(2^(n+3) : ℕ)] := by
      apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
      have hh := eq x
      rw [h4, Nat.cast_mul, Nat.cast_ofNat] at hh
      rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
      exact hh
    have hm : (↑(2^(n+3) : ℕ) : ℤ) = 4 * ↑(2^(n+1) : ℕ) := by
      push_cast
      ring
    rw [hm] at h
    have h' := Int.ModEq.mul_left_cancel' (by decide : (4 : ℤ) ≠ 0) h
    change (↑(M x / 2) : ZMod (2^(n+1))) = ↑r
    rw [← Int.cast_natCast]
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr h'
  refine ⟨Q, hq, ?_, ?_⟩
  · intro x
    have hx : M x / 2 ≡ (Selmer.value n Q x).val [MOD 2^(n+1)] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp
        ((reduceQ x).trans (ZMod.natCast_zmod_val _).symm)
    have h := hx.mul_left' 2
    rw [Nat.mul_div_cancel' (he x), ← pow_succ'] at h
    exact h
  · intro x
    have h := congrArg (reduce n) (reduceQ x)
    rw [map_natCast, Selmer.value, map_intCast, Finset.sum_range_succ'] at h
    simpa [Int.cast_sum, pow_succ, show (2 : ZMod 2) = 0 by decide, liftBits] using! h

open Selmer Digits Module
open scoped fwdDiff
attribute [local instance] Fiber.g Fiber.r Fiber.c Fiber.a

variable {J : Type} [Fintype J] {I : J → Type} [∀ t, LinearOrder (I t)]
  [∀ t, Fintype (I t)]

/-- Joint realization from weighted tested entries `2*M` and polar ranks of
the actual halves `M/2`. No decomposition of the divided entries is assumed. -/
theorem joint_weighted (inverse : TensorInverse) (d L : ℕ) :
    ∃ r : ℕ, ∀ (P : ∀ t, Plan (I t) (L+2)),
      Fintype.card (Entries P) = d →
      ∀ (B : Type) [Fintype B] [DecidableEq B]
        (Y : Bits B → ∀ t, Fiber (I t) (L+2))
        (A : Entries P → Bits B →ₗ[ZMod 2] Bits B →ₗ[ZMod 2] ZMod 2),
      let M (p : Entries P) (x : Bits B) :=
        (Y x p.1).S.M p.2.val.1 p.2.val.2
      (∀ p, Good (fun x => (↑(2 * M p x) : R (L+3)))) →
      (∀ p x, 2 ∣ M p x) →
      (∀ p x y, A p x y =
        ↑(Δ_[x] (Δ_[y] (fun s => (↑(M p s / 2) : ℤ))) 0)) →
      (∀ a : Entries P → ZMod 2, a ≠ 0 → r < finrank (ZMod 2)
        (LinearMap.range (∑ i, a i • A i))) →
      (∀ x t i k, k < i → (P t).d i = 0 →
        (Y x t).S.M k i ≡ (P t).entry k i [MOD 2]) →
      ∃ x, ∀ t, (P t).success (Y x t) := by
  obtain ⟨r, hr⟩ := joint_prescription (I' := I) inverse d L
  refine ⟨r, ?_⟩
  intro P hd B _ _ Y A M good even hA rank h0
  choose Q hp hQ low using fun p => selected_entry (M p) (good p) (even p)
  refine hr P hd B Y Q hp ?_ h0 (fun x t p => hQ ⟨t,p⟩ x)
  have he (p : Entries P) :
      polar (BitPoly.of_coordinates (Q p 0) (hp p 0 (Nat.zero_le _))) = A p := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    rw [polar_apply, hA]
    simp only [fwdDiff, Int.cast_sub, Int.cast_natCast, low]
    rfl
  intro a ha
  have e : (∑ i, a i • polar (BitPoly.of_coordinates (Q i 0) (hp i 0 (Nat.zero_le _)))) =
      ∑ i, a i • A i := Finset.sum_congr rfl fun i _ => congrArg (a i • ·) (he i)
  rw [e]
  exact rank a ha

end Nilsson.Weighted
end

