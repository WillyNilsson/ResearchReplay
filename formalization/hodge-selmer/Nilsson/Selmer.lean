module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Category.Grp.Injective

/-!
# One obstruction matrix at every level

The column test and triangular prescription of §8.2 of Nilsson's
`selmer-patterns/selmer.tex`.  In this file, index j denotes the level
of exponent 2^(j+1). The group G models the *whole* 2-primary Selmer
group, with its alternating pairing pulled back from Sha. No finiteness
or bound on the exponent of G is assumed.
-/

public section

namespace Nilsson.Selmer

variable {I G R C : Type*} [LinearOrder I] [AddCommGroup G]
  [AddCommGroup R] [AddCommGroup C] {q : ℕ}

/-- The fixed eliminated coordinates represent a class at level j. -/
def Level (A : (I → ℤ) →+ R) (j : ℕ) (x : I → ℤ) : Prop :=
  ∃ r, A x = (2 ^ (j+1) : ℕ) • r

/-- Arithmetic input. The first group of fields describes the 2-Selmer
coordinates and duality. The second describes the residual operator after
elimination and the identification of its kernel at each level, compatible
with reduction. The last group gives the **same** lifted linear functional
at all levels and the cochain evaluation on actual residual obstructions.
There is no lifting assumption for columns of M. -/
structure Data (I G R C : Type*) [LinearOrder I] [AddCommGroup G]
    [AddCommGroup R] [AddCommGroup C] (q : ℕ) where
  base : (I → ZMod 2) →+ G
  independent : Function.Injective base
  killed : ∀ w, (2 : ℕ) • base w = 0
  spans : ∀ g, (2 : ℕ) • g = 0 → ∃ w, base w = g
  pair : G →+ G →+ C
  alt : ∀ x, pair x x = 0
  orthogonal : ∀ x, (∀ y, (2 : ℕ) • y = 0 → pair x y = 0) → ∃ z, (2 : ℕ) • z = x
  A : (I → ℤ) →+ R
  even : ∀ x, Level A 0 x
  cls : ℕ → (I → ℤ) → G
  first : ∀ x, cls 0 x = base (fun i => (x i : ZMod 2))
  onto : ∀ j ≤ q, ∀ g, (2 ^ (j+1) : ℕ) • g = 0 → ∃ x, Level A j x ∧ cls j x = g
  unique : ∀ j ≤ q, ∀ x y, Level A j x → Level A j y → cls j x = cls j y →
    ∃ z, x = y + (2 ^ (j+1) : ℕ) • z
  reduce : ∀ j < q, ∀ x, Level A (j+1) x → (2 : ℕ) • cls (j+1) x = cls j x
  Φ : R →+ I → ZMod (2 ^ (q+1))
  M : I → I → ℕ
  matrix : ∀ k i, Φ (A (Pi.single i 1)) k = ↑(2 * M k i)
  bit : ZMod 2 →+ C
  faithful : Function.Injective bit
  obstruction : ∀ j < q, ∀ x r, A x = (2 ^ (j+1) : ℕ) • r → ∀ k,
    pair (cls j x) (base (Pi.single k 1)) = bit ↑(Φ r k).val

namespace Data

variable (S : Data I G R C q)

/-- The chosen integral representative of a column and the corresponding class. -/
def e (i : I) : I → ℤ := Pi.single i 1

def u (i : I) : G := S.base (Pi.single i 1)

lemma lower {x : I → ℤ} {j : ℕ} (h : Level S.A (j+1) x) : Level S.A j x := by
  obtain ⟨r, hr⟩ := h
  exact ⟨(2 : ℕ) • r, by rw [hr, pow_succ _ (j+1), mul_smul]⟩

lemma initial (i : I) : S.cls 0 (e i) = S.u i := by
  rw [S.first, u]
  congr 1
  funext k
  by_cases hk : k = i
  · subst k
    simp [e]
  · simp [e, hk]

lemma project {i : I} {j : ℕ} (hj : j ≤ q) (h : Level S.A j (e i)) :
    (2 ^ j : ℕ) • S.cls j (e i) = S.u i := by
  induction j with
  | zero => simpa using S.initial i
  | succ j ih =>
    rw [pow_succ, mul_smul, S.reduce j hj _ h]
    exact ih (by omega) (S.lower h)

lemma torsion {i : I} {j : ℕ} (hj : j ≤ q) (h : Level S.A j (e i)) :
    (2 ^ (j+1) : ℕ) • S.cls j (e i) = 0 := by
  rw [pow_succ', mul_smul, S.project hj h]
  exact S.killed _

/-- A lift matching the old coordinates modulo 2^(j+1) is enough.
The residual does not see the change in coordinates at the next level. -/
theorem lift_fixed {x : I → ℤ} {j : ℕ} (hj : j < q) (h : Level S.A j x)
    (hz : ∃ z, (2 : ℕ) • z = S.cls j x)
    (ht : (2 ^ (j+1) : ℕ) • S.cls j x = 0) : Level S.A (j+1) x := by
  obtain ⟨z, hz⟩ := hz
  have ht' : (2 ^ (j+1+1) : ℕ) • z = 0 := by
    rw [pow_succ _ (j+1), mul_smul, hz, ht]
  obtain ⟨y, hy, rfl⟩ := S.onto (j+1) hj z ht'
  obtain ⟨t, rfl⟩ := S.unique j hj.le x y h (S.lower hy) (hz.symm.trans (S.reduce j hj y hy))
  obtain ⟨r, hr⟩ := hy
  obtain ⟨s, hs⟩ := S.even t
  refine ⟨r + s, ?_⟩
  rw [map_add, map_nsmul, hr, hs, smul_add, ← mul_smul, pow_succ _ (j+1)]
  simp

/-- Cancel the j low zero bits of an entry and retain the next bit. -/
private lemma extract {a v j : ℕ} (hj : j < q) (h : a ≡ 2^j * v [MOD 2^q]) :
    2^j ∣ a ∧ (↑(a / 2^j) : ZMod 2) = ↑v := by
  have hd : 2^j ∣ a := (h.dvd_iff (pow_dvd_pow _ hj.le)).mpr (dvd_mul_right _ _)
  refine ⟨hd, (ZMod.natCast_eq_natCast_iff ..).mpr ?_⟩
  apply Nat.ModEq.mul_left_cancel' (pow_ne_zero j (by decide : (2 : ℕ) ≠ 0))
  rw [Nat.mul_div_cancel' hd, ← pow_succ]
  exact h.of_dvd (pow_dvd_pow _ hj)

/-- Once the residual vanishes at level j, the *entire* jth bit column
computes the pairing on the original 2-Selmer coordinates. -/
theorem read_column {i : I} {j : ℕ} (hj : j < q) (h : Level S.A j (e i)) (k : I) :
    2^j ∣ S.M k i ∧
    S.pair (S.cls j (e i)) (S.u k) = S.bit ↑(S.M k i / 2^j) := by
  obtain ⟨r, hr⟩ := h
  have hφ : (↑(2 * S.M k i) : ZMod (2 ^ (q+1))) = ↑(2 ^ (j+1) * (S.Φ r k).val) := by
    rw [Nat.cast_mul (2 ^ (j+1)), ZMod.natCast_zmod_val, ← nsmul_eq_mul,
      ← Pi.smul_apply, ← map_nsmul, ← hr]
    exact (S.matrix k i).symm
  have hm := (ZMod.natCast_eq_natCast_iff ..).mp hφ
  rw [pow_succ' _ j, mul_assoc] at hm
  have hm := hm.of_dvd (show 2 * 2^q ∣ 2^(q+1) by rw [pow_succ'])
  obtain ⟨hd, hb⟩ := extract hj (Nat.ModEq.mul_left_cancel' (by decide) hm)
  exact ⟨hd, by rw [hb]; exact S.obstruction j hj _ r hr k⟩

lemma zero_iff {i : I} {j : ℕ} (hj : j < q) (h : Level S.A j (e i)) (k : I) :
    S.pair (S.cls j (e i)) (S.u k) = 0 ↔ 2^(j+1) ∣ S.M k i := by
  obtain ⟨hd, hread⟩ := S.read_column hj h k
  rw [hread, ← map_zero S.bit, S.faithful.eq_iff, ZMod.natCast_eq_zero_iff, pow_succ,
    ← Nat.dvd_div_iff_mul_dvd hd]

variable [Fintype I]

lemma expand (v : I → ZMod 2) : S.base v = ∑ i, (v i).val • S.u i := by
  have hv : v = ∑ i, (v i).val • (Pi.single i (1 : ZMod 2) : I → ZMod 2) := by
    refine (Finset.univ_sum_single v).symm.trans ?_
    apply Finset.sum_congr rfl
    intro i _
    funext k
    by_cases hk : k = i
    · subst k
      simp [nsmul_eq_mul]
    · simp [hk]
  conv => lhs; rw [hv]
  simp only [map_sum, map_nsmul, u]

/-- If the next digit vanishes on all basis vectors, duality supplies
a half in the total group, hence a lift with the fixed coordinates. -/
lemma next {i : I} {j : ℕ} (hj : j < q) (h : Level S.A j (e i))
    (hpair : ∀ k, S.pair (S.cls j (e i)) (S.u k) = 0) : Level S.A (j+1) (e i) := by
  apply S.lift_fixed hj h _ (S.torsion hj.le h)
  apply S.orthogonal
  intro y hy
  obtain ⟨w, rfl⟩ := S.spans y hy
  rw [S.expand, map_sum]
  simp only [map_nsmul, hpair, smul_zero, Finset.sum_const_zero]

/-- The column test of §8.2, simultaneous for any number of levels.
Index j here denotes level 2^(j+1) of the manuscript. -/
theorem column_test (i : I) {j : ℕ} (hj : j ≤ q) :
    Level S.A j (e i) ↔ ∀ k, 2^j ∣ S.M k i := by
  induction j with
  | zero => simp [S.even]
  | succ j ih =>
    constructor
    · intro h k
      -- Use the previous-level obstruction and the explicit half at level j+1.
      apply (S.zero_iff hj (S.lower h) k).mp
      rw [← S.reduce j hj _ h]
      change (S.pair.flip (S.u k)) ((2 : ℕ) • S.cls (j+1) (e i)) = 0
      rw [map_nsmul]
      change (2 : ℕ) • S.pair (S.cls (j+1) (e i)) (S.u k) = 0
      rw [← map_nsmul, u, S.killed, map_zero]
    · intro h
      have h' := (ih (by omega)).mpr fun k => dvd_trans (pow_dvd_pow _ j.le_succ) (h k)
      exact S.next hj h' fun k => (S.zero_iff hj h' k).mpr (h k)

end Data

/-- Sorted cyclic factors of order 2^(d i + 1), paired by an involution.
Only the strict upper triangle is prescribed. Even there the congruence
in a given column is required only through the bit at its own depth. -/
structure Pattern (M : I → I → ℕ) (q : ℕ) where
  d : I → ℕ
  bound : ∀ i, d i < q
  sorted : Monotone d
  mate : I → I
  swap : ∀ i, mate (mate i) = i
  distinct : ∀ i, mate i ≠ i
  same : ∀ i, d (mate i) = d i
  upper : ∀ i k, k < i →
    M k i ≡ (if k = mate i then 2^(d i) else 0) [MOD 2^(d i + 1)]

namespace Data

variable (S : Data I G R C q) (P : Pattern S.M q)
include P

private lemma upper_zero {k i : I} (hki : k < i) {j : ℕ} (hj : j ≤ P.d i) :
    2^(j+1) ∣ S.M k i ↔ ¬ (k = P.mate i ∧ j = P.d i) := by
  rw [(P.upper i k hki).dvd_iff (pow_dvd_pow _ (Nat.succ_le_succ hj))]
  by_cases hk : k = P.mate i
  · rw [ite_eq_left hk, Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)]
    simp only [hk, true_and]
    omega
  · simp [hk]

omit P in
private lemma skew (x y : G) : S.pair x y + S.pair y x = 0 := by
  have h := S.alt (y+x)
  simpa only [map_add, AddMonoidHom.add_apply, S.alt, zero_add, add_zero] using h

/-- On surviving coordinates the alternating pairing is determined by
the upper triangle, including when input and output lie in opposite order. -/
lemma on_survivors {i k : I} {j : ℕ}
    (hi : j ≤ P.d i) (hk : j ≤ P.d k) (xi : Level S.A j (e i)) (xk : Level S.A j (e k)) :
    S.pair (S.cls j (e i)) (S.u k) = 0 ↔ ¬ (k = P.mate i ∧ j = P.d i) := by
  have hj := lt_of_le_of_lt hi (P.bound i)
  rcases lt_trichotomy k i with hki | rfl | hik
  · exact (S.zero_iff hj xi k).trans (S.upper_zero P hki hi)
  · rw [← S.project hj.le xi, map_nsmul, S.alt, smul_zero]
    simp [(P.distinct k).symm]
  · have hs : S.pair (S.cls j (e i)) (S.u k) + S.pair (S.cls j (e k)) (S.u i) = 0 := by
      rw [← S.project hj.le xi, ← S.project hj.le xk, map_nsmul, map_nsmul,
        ← smul_add, S.skew, smul_zero]
    rw [eq_neg_of_add_eq_zero_left hs, neg_eq_zero, S.zero_iff hj xk, S.upper_zero P hik hk]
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
theorem triangular_lift {j : ℕ} {i : I} (h : j ≤ P.d i) : Level S.A j (e i) := by
  induction j generalizing i with
  | zero => exact S.even _
  | succ j ih =>
    have hj : j < q := lt_of_le_of_lt (by omega) (P.bound i)
    have hi : j ≤ P.d i := by omega
    apply S.next hj (ih hi)
    intro k
    rcases lt_or_ge k i with hk | hk
    · rw [S.zero_iff hj (ih hi), S.upper_zero P hk hi]
      omega
    · have h' := hi.trans (P.sorted hk)
      rw [S.on_survivors P hi h' (ih hi) (ih h')]
      omega

/-- The selected row detects exactly the paired coordinate amongst those
that have survived so far. -/
lemma detects (i k : I) (hk : P.d i ≤ P.d k) :
    S.pair (S.cls (P.d i) (e (P.mate i))) (S.u k) = 0 ↔ k ≠ i := by
  have hi := (P.same i).ge
  rw [S.on_survivors P hi hk (S.triangular_lift P hi) (S.triangular_lift P hk)]
  simp [P.swap, P.same]

/-- The converse lifting constraint. A coordinate at depth i is excluded
as soon as its class would have to be divisible by 2^(d i + 1). -/
theorem support {j : ℕ} (x : G) (w : I → ZMod 2) (hx : (2^j : ℕ) • x = S.base w)
    (i : I) (hi : P.d i < j) : w i = 0 := by
  induction j generalizing x i with
  | zero => omega
  | succ j ih =>
    have hx' : (2^j : ℕ) • (2 : ℕ) • x = S.base w := by
      rwa [← mul_smul, ← pow_succ]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | h
    · exact ih _ hx' i h
    subst j
    let y := S.cls (P.d i) (e (P.mate i))
    have ht : (2 ^ (P.d i+1) : ℕ) • y = 0 :=
      S.torsion (P.bound i).le (S.triangular_lift P (P.same i).ge)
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
      exact ((S.detects P i i le_rfl).mp hzero) rfl
    · intro k _ hne
      rw [map_nsmul]
      rcases lt_or_ge (P.d k) (P.d i) with hk | hk
      · simp [ih _ hx' k hk]
      · rw [(S.detects P i k hk).mpr hne, smul_zero]
    · simp

/-- Chosen lifts of maximal prescribed order. -/
def gen (i : I) : G := S.cls (P.d i) (e i)

lemma gen_top (i : I) : (2^(P.d i) : ℕ) • S.gen P i = S.u i :=
  S.project (P.bound i).le (S.triangular_lift P le_rfl)

lemma gen_killed (i : I) : (2^(P.d i+1) : ℕ) • S.gen P i = 0 :=
  S.torsion (P.bound i).le (S.triangular_lift P le_rfl)

/-- Every 2-Selmer image, at levels including those **beyond** q.
The left hand side models W_(j+1) inside W = G[2]. -/
theorem image_iff (j : ℕ) (w : I → ZMod 2) :
    (∃ x, (2^j : ℕ) • x = S.base w) ↔ ∀ i, P.d i < j → w i = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    exact S.support P x w hx
  · intro h
    refine ⟨∑ i, (w i).val • (2^(P.d i - j) : ℕ) • S.gen P i, ?_⟩
    rw [Finset.smul_sum, S.expand]
    apply Finset.sum_congr rfl
    intro i _
    rcases lt_or_ge (P.d i) j with hi | hi
    · simp [h i hi]
    · rw [smul_comm (2^j : ℕ), ← mul_smul (2^j : ℕ), ← pow_add, Nat.add_sub_of_le hi, S.gen_top]

/-- The homomorphism taking the prescribed cyclic generators to their
actual Selmer lifts. -/
def combine : (∀ i, ZMod (2^(P.d i + 1))) →+ G :=
  AddMonoidHom.mk' (fun c => ∑ i, (c i).val • S.gen P i) (by
    intro a b
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.add_apply, ZMod.val_add, ← add_smul]
    exact (nsmul_eq_mod_nsmul _ (S.gen_killed P i)).symm)

lemma combine_nat (c : I → ℕ) :
    S.combine P (fun i => ↑(c i)) = ∑ i, c i • S.gen P i := by
  change (∑ i, (↑(c i) : ZMod (2^(P.d i + 1))).val • S.gen P i) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [ZMod.val_natCast]
  exact (nsmul_eq_mod_nsmul _ (S.gen_killed P i)).symm

/-- Descend on the order of x. The last nonzero double of x can be
subtracted off using only cyclic factors of sufficient order. -/
theorem generate (x : G) (j : ℕ) (hx : (2^j : ℕ) • x = 0) : ∃ c, S.combine P c = x := by
  induction j generalizing x with
  | zero =>
    simp only [pow_zero, one_smul] at hx
    exact ⟨0, (map_zero _).trans hx.symm⟩
  | succ j ih =>
    rw [pow_succ', mul_smul] at hx
    obtain ⟨w, hw⟩ := S.spans _ hx
    let c : I → ℕ := fun i => (w i).val * 2^(P.d i - j)
    let a : ∀ i, ZMod (2^(P.d i + 1)) := fun i => ↑(c i)
    have h : (2^j : ℕ) • S.combine P a = (2^j : ℕ) • x := by
      rw [← hw, S.combine_nat P c, Finset.smul_sum, S.expand]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [c]
      rcases lt_or_ge (P.d i) j with hi | hi
      · simp [S.support P x w hw.symm i hi]
      · rw [mul_smul, smul_comm (2^j : ℕ), ← mul_smul (2^j : ℕ), ← pow_add,
          Nat.add_sub_of_le hi, S.gen_top]
    have h' : (2^j : ℕ) • (x - S.combine P a) = 0 := by
      rw [smul_sub, h, sub_self]
    obtain ⟨b, hb⟩ := ih _ h'
    exact ⟨b+a, by rw [map_add, hb, sub_add_cancel]⟩

omit P in
private lemma two_coord {d : ℕ} (a : ZMod (2^(d+1))) (h : (2 : ℕ) • a = 0) :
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

lemma kernel_two (a : ∀ i, ZMod (2^(P.d i + 1))) (ha : (2 : ℕ) • a = 0)
    (hz : S.combine P a = 0) : a = 0 := by
  choose w hw using fun i => two_coord (a i) (congrFun ha i)
  have he : S.combine P a = S.base w := by
    change (∑ i, (a i).val • S.gen P i) = _
    rw [S.expand]
    apply Finset.sum_congr rfl
    intro i _
    rw [hw, mul_smul, S.gen_top]
  have hw' : w = 0 := S.independent (he.symm.trans (hz.trans (map_zero S.base).symm))
  funext i
  have ht := hw i
  simp [hw'] at ht
  exact ht

theorem independent_generators : Function.Injective (S.combine P) := by
  have ker : ∀ j : ℕ, ∀ a, (2^j : ℕ) • a = 0 → S.combine P a = 0 → a = 0 := by
    intro j
    induction j with
    | zero =>
      intro a ha _
      simpa using ha
    | succ j ih =>
      intro a ha hz
      apply S.kernel_two P a _ hz
      apply ih
      · rwa [← mul_smul, ← pow_succ]
      · rw [map_nsmul, hz, smul_zero]
  intro a b hab
  apply sub_eq_zero.mp
  apply ker q
  · funext i
    rw [Pi.smul_apply, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff ..).mpr
      (pow_dvd_pow _ (P.bound i)), zero_mul, Pi.zero_apply]
  · rw [map_sub, hab, sub_self]

/-- §8.2, the group-theoretic conclusion. The input is the sorted upper
triangle and the residual/cochain data. The result is a decomposition of
the **entire** group, even though only finitely many levels were tested. -/
noncomputable def entire_group (primary : ∀ x : G, ∃ j : ℕ, (2^j : ℕ) • x = 0) :
    G ≃+ (∀ i, ZMod (2^(P.d i + 1))) :=
  (AddEquiv.ofBijective (S.combine P) ⟨S.independent_generators P, fun x => by
    obtain ⟨j, hx⟩ := primary x
    exact S.generate P x j hx⟩).symm

end Data

namespace Pattern
variable {M : I → I → ℕ} (P : Pattern M q)

/-- Choose just the earlier index in each prescribed pair. -/
abbrev First := {i : I // i < P.mate i}

/-- One copy of the prescribed product. -/
abbrev Target := ∀ i : P.First, ZMod (2^(P.d i + 1))

private def indices : (P.First ⊕ P.First) ≃ I where
  toFun := Sum.elim Subtype.val (fun i => P.mate i)
  invFun := fun i =>
    if h : i < P.mate i then Sum.inl ⟨i, h⟩
    else Sum.inr ⟨P.mate i, by rw [P.swap]; exact lt_of_le_of_ne (le_of_not_gt h) (P.distinct _)⟩
  left_inv := by
    rintro (i | i)
    · simp [i.property]
    · have h : ¬ P.mate i < P.mate (P.mate i) := by
        rw [P.swap]
        exact not_lt_of_ge i.property.le
      simp only [Sum.elim_inr, h, ↓reduceDIte]
      exact congrArg Sum.inr (Subtype.ext (P.swap i))
  right_inv := by
    intro i
    dsimp only
    split
    · rfl
    · exact P.swap i

/-- Separate the two isomorphic products without assuming a particular
adjacency convention on the ordered index set. -/
def split : (∀ i, ZMod (2^(P.d i + 1))) ≃+ P.Target × P.Target :=
  let Z := fun i => ZMod (2^(P.d i + 1))
  let a : (∀ i, Z i) ≃+ P.Target × (∀ i : P.First, Z (P.mate i)) :=
    { toEquiv := (Equiv.piCongrLeft Z P.indices).symm.trans
        (Equiv.sumPiEquivProdPi (fun t => Z (P.indices t)))
      map_add' := fun _ _ => rfl }
  let b : (∀ i : P.First, Z (P.mate i)) ≃+ P.Target :=
    AddEquiv.piCongrRight fun i =>
      (ZMod.ringEquivCongr (show 2^(P.d (P.mate i) + 1) = 2^(P.d i + 1) by
        rw [P.same])).toAddEquiv
  a.trans (AddEquiv.prodCongr (AddEquiv.refl _) b)
end Pattern

namespace Data
variable (S : Data I G R C q) (P : Pattern S.M q) [Fintype I]
  (primary : ∀ x : G, ∃ j : ℕ, (2^j : ℕ) • x = 0)
include P primary

theorem bounded (x : G) : (2^q : ℕ) • x = 0 := by
  let f := S.entire_group P primary
  apply f.injective
  rw [map_nsmul, map_zero]
  funext i
  rw [Pi.smul_apply, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff ..).mpr
    (pow_dvd_pow _ (P.bound i)), zero_mul, Pi.zero_apply]

/-- Every subgroup closed under taking halves internally is zero.
In particular the divisible Kummer image vanishes. -/
theorem divisible_zero (D : G → Prop)
    (half : ∀ x, D x → ∃ z, D z ∧ (2 : ℕ) • z = x) (x : G) (hx : D x) : x = 0 := by
  have h : ∀ j : ℕ, ∀ y, D y → ∃ z, (2^j : ℕ) • z = y := by
    intro j
    induction j with
    | zero => exact fun y _ => ⟨y, by simp⟩
    | succ j ih =>
      intro y hy
      obtain ⟨t, ht, rfl⟩ := half y hy
      obtain ⟨z, rfl⟩ := ih _ ht
      exact ⟨z, by rw [pow_succ', mul_smul]⟩
  obtain ⟨z, rfl⟩ := h q x hx
  exact S.bounded P primary z

/-- The modeled Kummer quotient is the full **double** of the target. -/
noncomputable def sha_double {H : Type*} [AddCommGroup H] (π : G →+ H)
    (onto : Function.Surjective π)
    (half : ∀ x, π x = 0 → ∃ z, π z = 0 ∧ (2 : ℕ) • z = x) :
    H ≃+ P.Target × P.Target :=
  have hinj : Function.Injective π := by
    intro a b hab
    apply sub_eq_zero.mp
    exact S.divisible_zero P primary (fun x => π x = 0) half (a-b)
      (by rw [map_sub, hab, sub_self])
  (AddEquiv.ofBijective π ⟨hinj, onto⟩).symm.trans ((S.entire_group P primary).trans P.split)

end Data
end Nilsson.Selmer

namespace Nilsson.Selmer

universe u

variable {Q C : Type u} [AddCommGroup Q] [AddCommGroup C] [DivisibleBy C ℤ]
  {G : Type*} [AddCommGroup G]

/-- Pullback of a perfect pairing on the quotient by a 2-divisible kernel. -/
structure PerfectMod (pair : G →+ G →+ C) (Q : Type u) [AddCommGroup Q] where
  π : G →+ Q
  onto : Function.Surjective π
  half : ∀ x, π x = 0 → ∃ z, π z = 0 ∧ (2 : ℕ) • z = x
  B : Q →+ Q →+ C
  perfect : Function.Bijective B
  pullback : ∀ x y, pair x y = B (π x) (π y)

namespace PerfectMod

variable {pair : G →+ G →+ C} (D : PerfectMod pair Q)
include D

omit [DivisibleBy C ℤ] in
lemma kernel_divisible (j : ℕ) (x : G) (hx : D.π x = 0) :
    ∃ z, D.π z = 0 ∧ (2^j : ℕ) • z = x := by
  induction j generalizing x with
  | zero => exact ⟨x, hx, by simp⟩
  | succ j ih =>
    obtain ⟨y, hy, rfl⟩ := D.half x hx
    obtain ⟨z, hz, rfl⟩ := ih y hy
    exact ⟨z, hz, by rw [pow_succ', mul_smul]⟩

/- A character vanishing on Q[n] is n times a character. Descend to nQ,
then extend along nQ ↪ Q by Baer's criterion for a divisible target. -/
omit D in
private lemma divide_char (n : ℕ) (f : Q →+ C) (hf : ∀ x, n • x = 0 → f x = 0) :
    ∃ g : Q →+ C, n • g = f := by
  let m : Q →+ Q := AddMonoidHom.mk' (fun x => n • x) (smul_add n)
  have hk : m.rangeRestrict.ker ≤ f.ker := by
    intro x h
    exact hf x (congrArg Subtype.val (AddMonoidHom.mem_ker.mp h))
  let a := (m.rangeRestrict.liftOfSurjective m.rangeRestrict_surjective) ⟨f, hk⟩
  have ha (x : Q) : a (m.rangeRestrict x) = f x :=
    AddMonoidHom.liftOfRightInverse_comp_apply m.rangeRestrict _
      (Function.rightInverse_surjInv m.rangeRestrict_surjective) ⟨f, hk⟩ x
  let _ : Module.Injective ℤ C := (Module.Baer.of_divisible C).injective
  obtain ⟨g, hg⟩ := Module.Injective.out m.range.subtype.toIntLinearMap
    m.range.subtype_injective a.toIntLinearMap
  refine ⟨g.toAddMonoidHom, AddMonoidHom.ext fun x => ?_⟩
  rw [AddMonoidHom.nsmul_apply, ← map_nsmul]
  exact (hg (m.rangeRestrict x)).trans (ha x)

/-- Orthogonality to all 2^j-torsion is equivalent to 2^j-divisibility.
In particular j = 1 supplies the duality input of the column test. -/
theorem annihilator (j : ℕ) (x : G) :
    (∀ y, (2^j : ℕ) • y = 0 → pair x y = 0) ↔ ∃ z, (2^j : ℕ) • z = x := by
  constructor
  · intro hx
    have hQ : ∀ v, (2^j : ℕ) • v = 0 → D.B (D.π x) v = 0 := by
      intro v hv
      obtain ⟨y, rfl⟩ := D.onto v
      obtain ⟨t, ht, he⟩ := D.kernel_divisible j ((2^j : ℕ) • y) (by rwa [map_nsmul])
      have hz := hx (y - t) (by rw [smul_sub, he, sub_self])
      rwa [D.pullback, map_sub, ht, sub_zero] at hz
    obtain ⟨f, hf⟩ := divide_char (2^j) _ hQ
    obtain ⟨z, rfl⟩ := D.perfect.2 f
    obtain ⟨w, rfl⟩ := D.onto z
    have hker : D.π (x - (2^j : ℕ) • w) = 0 := by
      rw [map_sub, map_nsmul, sub_eq_zero]
      exact D.perfect.1 (by rw [map_nsmul, hf])
    obtain ⟨t, _, ht⟩ := D.kernel_divisible j _ hker
    exact ⟨t+w, by rw [smul_add, ht, sub_add_cancel]⟩
  · rintro ⟨z, rfl⟩ y hy
    rw [map_nsmul, AddMonoidHom.nsmul_apply, ← map_nsmul, hy, map_zero]

theorem orthogonal (x : G) (hx : ∀ y, (2 : ℕ) • y = 0 → pair x y = 0) :
    ∃ z, (2 : ℕ) • z = x := by
  simpa only [pow_one] using (D.annihilator 1 x).mp (by simpa only [pow_one] using hx)

/-- The higher pairing on W_(j+1) has radical W_(j+2). An element x of
G[2^(j+1)] represents the class 2^j • x. -/
theorem radical_iff (j : ℕ) (x : G) :
    (∀ y, (2^(j+1) : ℕ) • y = 0 → pair x ((2^j : ℕ) • y) = 0) ↔
      ∃ z, (2^(j+1) : ℕ) • z = (2^j : ℕ) • x := by
  rw [← D.annihilator]
  simp only [map_nsmul, AddMonoidHom.nsmul_apply]

end PerfectMod
end Nilsson.Selmer
