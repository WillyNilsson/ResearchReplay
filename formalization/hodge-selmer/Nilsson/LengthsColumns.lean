module

public import Nilsson.LengthsLevels

/-!
The triangular column proof at a fixed depth permits unpaired final
vectors. All earlier coordinates are paired as in thm:allsha.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Selmer

variable {I G R C : Type} [LinearOrder I] [AddCommGroup G]
  [AddCommGroup R] [AddCommGroup C] {q : ℕ}

structure TailPattern (M : I → I → ℕ) (q : ℕ) where
  d : I → ℕ
  bound : ∀ i, d i ≤ q
  sorted : Monotone d
  mate : I → I
  swap : ∀ i, mate (mate i) = i
  distinct : ∀ i, d i < q → mate i ≠ i
  same : ∀ i, d (mate i) = d i
  upper : ∀ i k, k < i →
    M k i ≡ (if k = mate i then 2^(d i) else 0) [MOD 2^(min q (d i + 1))]

namespace Data

variable (S : Data I G R C q) (P : TailPattern S.M q)
include P

private lemma tail_upper_zero {k i : I} (hki : k < i) {j : ℕ} (hj : j ≤ P.d i) (hj' : j < q) :
    2^(j+1) ∣ S.M k i ↔ ¬ (k = P.mate i ∧ j = P.d i) := by
  rw [(P.upper i k hki).dvd_iff (pow_dvd_pow _ (le_min hj' (Nat.succ_le_succ hj)))]
  by_cases hk : k = P.mate i
  · rw [ite_eq_left hk, Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)]
    simp only [hk, true_and]
    omega
  · simp [hk]

omit P in
private lemma tail_skew (x y : G) : S.pair x y + S.pair y x = 0 := by
  have h := S.alt (y+x)
  simpa only [map_add, AddMonoidHom.add_apply, S.alt, zero_add, add_zero] using h

/-- On surviving coordinates the alternating pairing is determined by
the upper triangle, including when input and output lie in opposite order. -/
lemma tail_on_survivors {i k : I} {j : ℕ}
    (hj : j < q) (hi : j ≤ P.d i) (hk : j ≤ P.d k) (xi : Level S.A j (e i)) (xk : Level S.A j (e k)) :
    S.pair (S.cls j (e i)) (S.u k) = 0 ↔ ¬ (k = P.mate i ∧ j = P.d i) := by
  rcases lt_trichotomy k i with hki | rfl | hik
  · exact (S.zero_iff hj xi k).trans (S.tail_upper_zero P hki hi hj)
  · rw [← S.project hj.le xi, map_nsmul, S.alt, smul_zero]
    exact iff_of_true rfl (fun h => P.distinct k (h.2 ▸ hj) h.1.symm)
  · have hs : S.pair (S.cls j (e i)) (S.u k) + S.pair (S.cls j (e k)) (S.u i) = 0 := by
      rw [← S.project hj.le xi, ← S.project hj.le xk, map_nsmul, map_nsmul,
        ← smul_add, S.tail_skew, smul_zero]
    rw [eq_neg_of_add_eq_zero_left hs, neg_eq_zero, S.zero_iff hj xk, S.tail_upper_zero P hik hk hj]
    have hm : i = P.mate k ↔ k = P.mate i := by
      constructor
      · intro h
        rw [h, P.swap]
      · intro h
        rw [h, P.swap]
    rw [hm]
    by_cases h : k = P.mate i
    · simp [h, P.same]
    · simp [h]

variable [Fintype I]

/-- At every prescribed depth, all the intended columns lift.
Earlier rows, absent from the current pairing, are checked separately. -/
theorem tail_triangular_lift {j : ℕ} {i : I} (h : j ≤ P.d i) : Level S.A j (e i) := by
  induction j generalizing i with
  | zero => exact S.even _
  | succ j ih =>
    have hj : j < q := lt_of_lt_of_le (by omega) (P.bound i)
    have hi : j ≤ P.d i := by omega
    apply S.next hj (ih hi)
    intro k
    rcases lt_or_ge k i with hk | hk
    · rw [S.zero_iff hj (ih hi), S.tail_upper_zero P hk hi hj]
      omega
    · have h' := hi.trans (P.sorted hk)
      rw [S.tail_on_survivors P hj hi h' (ih hi) (ih h')]
      omega

/-- The selected row detects exactly the paired coordinate amongst those
that have survived so far. -/
lemma tail_detects (i k : I) (hj : P.d i < q) (hk : P.d i ≤ P.d k) :
    S.pair (S.cls (P.d i) (e (P.mate i))) (S.u k) = 0 ↔ k ≠ i := by
  have hi := (P.same i).ge
  rw [S.tail_on_survivors P hj hi hk (S.tail_triangular_lift P hi) (S.tail_triangular_lift P hk)]
  simp [P.swap, P.same]

/-- The converse lifting constraint. A coordinate at depth i is excluded
as soon as its class would have to be divisible by 2^(d i + 1). -/
theorem tail_support {j : ℕ} (x : G) (w : I → ZMod 2) (hx : (2^j : ℕ) • x = S.base w)
    (i : I) (hi : P.d i < j) (hj : j ≤ q) : w i = 0 := by
  induction j generalizing x i with
  | zero => omega
  | succ j ih =>
    have hx' : (2^j : ℕ) • (2 : ℕ) • x = S.base w := by
      rwa [← mul_smul, ← pow_succ]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
    · exact ih _ hx' i h (by omega)
    subst j
    let y := S.cls (P.d i) (e (P.mate i))
    have ht : (2 ^ (P.d i+1) : ℕ) • y = 0 :=
      S.torsion (P.bound i) (S.tail_triangular_lift P (P.same i).ge)
    have hzero : S.pair y (S.base w) = 0 := by
      rw [← hx, map_nsmul]
      change (2 ^ (P.d i+1) : ℕ) • S.pair.flip x y = 0
      rw [← map_nsmul, ht, map_zero]
    rw [S.expand, map_sum, Finset.sum_eq_single i] at hzero
    · rw [map_nsmul] at hzero
      by_contra hn
      have hv : (w i).val = 1 := by
        have hne : (w i).val ≠ 0 := by simpa using hn
        have hlt := (w i).val_lt
        omega
      rw [hv, one_smul] at hzero
      exact ((S.tail_detects P i i hj le_rfl).mp hzero) rfl
    · intro k _ hne
      rw [map_nsmul]
      rcases lt_or_ge (P.d k) (P.d i) with hk | hk
      · simp [ih _ hx' k hk (by omega)]
      · rw [(S.tail_detects P i k hj hk).mpr hne, smul_zero]
    · simp

/-- Chosen lifts at the requested depths, truncated at q+1. -/
def tail_gen (i : I) : G := S.cls (P.d i) (e i)

lemma tail_gen_top (i : I) : (2^(P.d i) : ℕ) • S.tail_gen P i = S.u i :=
  S.project (P.bound i) (S.tail_triangular_lift P le_rfl)

lemma tail_gen_killed (i : I) : (2^(P.d i+1) : ℕ) • S.tail_gen P i = 0 :=
  S.torsion (P.bound i) (S.tail_triangular_lift P le_rfl)

/-- The homomorphism taking the prescribed cyclic generators to their
actual Selmer lifts. -/
def tail_combine : (∀ i, ZMod (2^(P.d i + 1))) →+ G :=
  AddMonoidHom.mk' (fun c => ∑ i, (c i).val • S.tail_gen P i) (by
    intro a b
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.add_apply, ZMod.val_add, ← add_smul]
    exact (nsmul_eq_mod_nsmul _ (S.tail_gen_killed P i)).symm)

lemma tail_combine_nat (c : I → ℕ) :
    S.tail_combine P (fun i => ↑(c i)) = ∑ i, c i • S.tail_gen P i := by
  change (∑ i, (↑(c i) : ZMod (2^(P.d i + 1))).val • S.tail_gen P i) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [ZMod.val_natCast]
  exact (nsmul_eq_mod_nsmul _ (S.tail_gen_killed P i)).symm

/-- Descend on the order of x. The last nonzero double of x can be
subtracted off using only cyclic factors of sufficient order. -/
theorem tail_generate (x : G) (j : ℕ) (hx : (2^j : ℕ) • x = 0) (hj : j ≤ q+1) : ∃ c, S.tail_combine P c = x := by
  induction j generalizing x with
  | zero =>
    simp only [pow_zero, one_smul] at hx
    exact ⟨0, (map_zero _).trans hx.symm⟩
  | succ j ih =>
    rw [pow_succ', mul_smul] at hx
    obtain ⟨w, hw⟩ := S.spans _ hx
    let c : I → ℕ := fun i => (w i).val * 2^(P.d i - j)
    let a : ∀ i, ZMod (2^(P.d i + 1)) := fun i => ↑(c i)
    have h : (2^j : ℕ) • S.tail_combine P a = (2^j : ℕ) • x := by
      rw [← hw, S.tail_combine_nat P c, Finset.smul_sum, S.expand]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [c]
      rcases lt_or_ge (P.d i) j with hi | hi
      · simp [S.tail_support P x w hw.symm i hi (by omega)]
      · rw [mul_smul, smul_comm (2^j : ℕ), ← mul_smul (2^j : ℕ), ← pow_add,
          Nat.add_sub_of_le hi, S.tail_gen_top]
    have h' : (2^j : ℕ) • (x - S.tail_combine P a) = 0 := by
      rw [smul_sub, h, sub_self]
    obtain ⟨b, hb⟩ := ih _ h' (by omega)
    exact ⟨b+a, by rw [map_add, hb, sub_add_cancel]⟩

omit P in
private lemma tail_two_coord {d : ℕ} (a : ZMod (2^(d+1))) (h : (2 : ℕ) • a = 0) :
    ∃ b : ZMod 2, a.val = b.val * 2^d := by
  have hd : 2^(d+1) ∣ 2 * a.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
    exact h
  have hl := a.val_lt
  generalize a.val = n at hd hl ⊢
  rw [pow_succ'] at hd
  obtain ⟨m, hm⟩ := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd
  have hm' : m < 2 := by
    rw [hm, pow_succ] at hl
    exact lt_of_mul_lt_mul_left hl (Nat.zero_le _)
  exact ⟨↑m, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hm', mul_comm, hm]⟩

lemma tail_kernel_two (a : ∀ i, ZMod (2^(P.d i + 1))) (ha : (2 : ℕ) • a = 0)
    (hz : S.tail_combine P a = 0) : a = 0 := by
  choose w hw using fun i => tail_two_coord (a i) (congrFun ha i)
  have he : S.tail_combine P a = S.base w := by
    change (∑ i, (a i).val • S.tail_gen P i) = _
    rw [S.expand]
    apply Finset.sum_congr rfl
    intro i _
    rw [hw, mul_smul, S.tail_gen_top]
  have hw' : w = 0 := S.independent (he.symm.trans (hz.trans (map_zero S.base).symm))
  funext i
  have ht := hw i
  simp [hw'] at ht
  exact ht

theorem tail_independent_generators : Function.Injective (S.tail_combine P) := by
  have ker : ∀ j : ℕ, ∀ a, (2^j : ℕ) • a = 0 → S.tail_combine P a = 0 → a = 0 := by
    intro j
    induction j with
    | zero =>
      intro a ha _
      simpa using ha
    | succ j ih =>
      intro a ha hz
      apply S.tail_kernel_two P a _ hz
      apply ih
      · rwa [← mul_smul, ← pow_succ]
      · rw [map_nsmul, hz, smul_zero]
  intro a b hab
  apply sub_eq_zero.mp
  apply ker (q+1)
  · funext i
    rw [Pi.smul_apply, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff ..).mpr
      (pow_dvd_pow _ (Nat.succ_le_succ (P.bound i))), zero_mul, Pi.zero_apply]
  · rw [map_sub, hab, sub_self]

def tail_level :
    Lengths.Level G (q+1) ≃+ Lengths.Product (fun i => P.d i + 1) :=
  let f : Lengths.Product (fun i => P.d i + 1) →+ Lengths.Level G (q+1) :=
    AddMonoidHom.mk' (fun c => ⟨S.tail_combine P c,by
      change (2^(q+1) : ℕ) • S.tail_combine P c = 0
      rw [← map_nsmul]
      have he : (2^(q+1) : ℕ) • c = 0 := by
        funext i
        rw [Pi.smul_apply,nsmul_eq_mul,(ZMod.natCast_eq_zero_iff _ _).mpr
          (pow_dvd_pow _ (Nat.succ_le_succ (P.bound i))),zero_mul,Pi.zero_apply]
      rw [he,map_zero]⟩) (fun _ _ => Subtype.ext (map_add _ _ _))
  (AddEquiv.ofBijective f ⟨fun _ _ he => S.tail_independent_generators P
    (congrArg Subtype.val he),fun x => by
      obtain ⟨c,hc⟩ := S.tail_generate P x.val _ x.property le_rfl
      exact ⟨c,Subtype.ext hc⟩⟩).symm

end Data
end Nilsson.Selmer
