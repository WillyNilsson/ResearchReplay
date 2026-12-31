module

public import Nilsson.Response
public import Mathlib.Data.Nat.GCD.Basic

/-!
# The forbidden primitive eigenvalue

Algebraic proof of Lemma `forbidden` from the existence of the auxiliary
products, the realized twisted bundles, the projective bundle relations
and hard Lefschetz. No injectivity of top Chern action is assumed.
-/

@[expose] public section
namespace Nilsson.Cyclic

open Finset

universe v
variable {S R : Type v} [CommRing S] [CommRing R]

/-- A rank-r bundle over a finite cover of a base of dimension D. The
coefficients c j are signed Chern classes on the cover. The total space
is the bundle of line quotients. The only hard Lefschetz input needed
here is multiplication by ξ one degree below its middle dimension. -/
structure Bundle (S : Type v) [CommRing S] (D r : ℕ) (x u : S) where
  B : Type v
  T : Type v
  [base : CommRing B]
  [total : CommRing T]
  cover : S →+* B
  cover_inj : Function.Injective cover
  pull : B →+* T
  ξ : T
  c : ℕ → B
  unit : c 0 = 1
  scale : B
  chern : c r = scale * cover x
  relation : ∑ j ∈ range (r+1), ξ^(r-j) * pull (c j) = 0
  piece : ℕ → AddSubgroup T
  degree : ∀ j < r, ξ^(r-1-j) * pull (c j * cover u) ∈ piece (D+r-2)
  hard : ∀ w ∈ piece (D+r-2), ξ*w = 0 → w = 0
  push : T →+ B
  coefficient : ∀ j < r, ∀ b : B, push (ξ^(r-1-j)*pull b) = if j=0 then b else 0

/-- Equation `top` at an arbitrary input u. -/
theorem top_chern {D r : ℕ} {x u : S} (B : Bundle S D r x u)
    (hr : 0 < r) (h : x*u = 0) : u = 0 := by
  let := B.base
  let := B.total
  let w := ∑ j ∈ range r, B.ξ^(r-1-j) * B.pull (B.c j * B.cover u)
  have hw : w ∈ B.piece (D+r-2) :=
    (B.piece _).sum_mem fun j hj => B.degree j (mem_range.mp hj)
  have he : B.ξ*w = 0 := by
    have H := congrArg (· * B.pull (B.cover u)) B.relation
    have hz : B.pull (B.c r) * B.pull (B.cover u) = 0 := by
      rw [← map_mul, B.chern, mul_assoc, ← map_mul, h, map_zero, mul_zero, map_zero]
    rw [sum_range_succ, add_mul, sum_mul, Nat.sub_self, pow_zero, one_mul, hz,
      add_zero, zero_mul] at H
    rw [← H]
    unfold w
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [← mul_assoc, ← pow_succ', show r-1-j+1 = r-j by omega, map_mul, mul_assoc]
  have hpush : B.push w = B.cover u := by
    unfold w
    rw [map_sum, sum_eq_single_of_mem 0 (mem_range.mpr hr)]
    · rw [B.coefficient _ hr, ite_eq_left rfl, B.unit, one_mul]
    intro j hj hj0
    rw [B.coefficient _ (mem_range.mp hj), ite_eq_right hj0]
  apply B.cover_inj
  rw [← hpush, B.hard _ hw he, map_zero, map_zero]

def dimension (N n d m : ℕ) := (m+1)*(N+len n d+1)
def totalRank (n d m : ℕ) := (m+1)*(rank n d + rank n d)

/-- The auxiliary product has exactly the degree needed by `top`. -/
theorem degree_match (N n d m : ℕ) (hd : d ≤ N) :
    (m+1)*(N-d) + totalRank n d m = dimension N n d m := by
  unfold totalRank dimension
  rw [← mul_add, show N-d + (rank n d + rank n d) = N + len n d + 1 by
    unfold rank len; omega]

/-- Geometric inputs on the product of m+1 copies. An insertion sends v
to the tensor obtained by replacing the i-th copy of u by v. Only even
operator action is used. A cover and bundle may be chosen separately for
each tuple of positive twists. -/
structure ProductData (R : Type v) [CommRing R] (N n d m p : ℕ) (a α : ℚ)
    (L C u y : R) where
  S : Type v
  [comm : CommRing S]
  [alg : Algebra ℚ S]
  copy : Fin (m+1) → R →+* S
  insert : Fin (m+1) → R →+ S
  U : S
  tensor : ∀ i, insert i u = U
  insertL : ∀ i v, insert i (L*v) = copy i L * insert i v
  insertC : ∀ i v, insert i (C*v) = copy i C * insert i v
  insertY : ∀ i v, insert i (y*v) = copy i y * insert i v
  same : ∀ i, copy i y = copy 0 y
  z : Fin (m+1) → S
  w : Fin (m+1) → S
  hz : ∀ i, z i ^ (len n d + 1) = 0
  hw : ∀ i, w i ^ 2 = 0
  kunneth : L^d*u ≠ 0 → full n d (fun i => copy i L) z w * U ≠ 0
  realize : 3 ≤ m+1 → N < 2*d → d < N → N+1 < rank n d →
    (m+1)*(N-d) + totalRank n d m = dimension N n d m →
    ∀ A A' B B' : Fin (m+1) → ℚ, (∀ i, 0 < A i ∧ 0 < A' i ∧ 0 < B i ∧ 0 < B' i) →
    ∀ q : ℕ, 0 < q → Nat.Coprime p q →
    Nonempty (Bundle S (dimension N n d m) (totalRank n d m)
      (perturb (finRotate _) n d a α (fun i => copy i L) z (fun i => copy i C) w
        A A' B B' (q:ℚ)⁻¹) U)

variable [Algebra ℚ R]

/-- Extract the cyclic obstruction on any product of the selected length. -/
theorem impossible_length {N n d m p : ℕ} {a α c : ℚ} {L C u y : R}
    (P : ProductData R N n d m p a α L C u y)
    (hm : 2 ≤ m) (hN : N < 2*d) (hd : d < N) (hs : N+1 < rank n d)
    (hp : L^(d+1)*u = 0) (hne : L^d*u ≠ 0) (hc : C^2 = 0)
    (he : C*u = y*(L^d*u)) (hy : y^2 = algebraMap ℚ R (-c))
    (kill : ∀ (S : Type v) [CommRing S] [Algebra ℚ S] (P : Frame S n d m c),
      ∃ (k : ℕ) (A A' B B' : Fin (m+1) → ℚ),
        (∀ i, 0 < A i ∧ 0 < A' i ∧ 0 < B i ∧ 0 < B' i) ∧
        perturb (finRotate _) n d a α P.H P.z P.C P.w A A' B B' (epsilon p k) * P.u = 0) :
    False := by
  let := P.comm
  let := P.alg
  have hins (i : Fin (m+1)) (j : ℕ) :
      P.insert i (L^j*u) = P.copy i L ^ j * P.U := by
    induction j with
    | zero => rw [pow_zero, one_mul, P.tensor, pow_zero, one_mul]
    | succ j ih => rw [pow_succ', mul_assoc, P.insertL, ih, ← mul_assoc, ← pow_succ']
  have htop := P.kunneth hne
  have hU : P.U ≠ 0 := fun hh => htop (by rw [hh, mul_zero])
  let frame : Frame P.S n d m c := {
    y := P.copy 0 y
    u := P.U
    H := fun i => P.copy i L
    z := P.z
    C := fun i => P.copy i C
    w := P.w
    root := by rw [← map_pow, hy, RingHom.map_rat_algebraMap]
    hh := fun i => by rw [← hins, hp, map_zero]
    hz := P.hz
    hw := P.hw
    hC := fun i => by
      have hh := congrArg (P.insert i) he
      rw [P.insertC, P.tensor, P.insertY, hins, P.same i] at hh
      exact hh
    hc := fun i => by rw [← map_pow, hc, map_zero]
    hn := htop }
  obtain ⟨k,A,A',B,B',hpos,hkill⟩ := kill _ frame
  have hcop : Nat.Coprime p (p*k+1) := by
    rw [Nat.coprime_mul_left_add_right]; exact Nat.coprime_one_right _
  obtain ⟨G⟩ := P.realize (by omega) hN hd hs (degree_match N n d m hd.le)
    A A' B B' hpos (p*k+1) (by omega) hcop
  have hr : 0 < totalRank n d m := by
    unfold totalRank rank
    positivity
  apply hU
  apply top_chern G hr
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  exact hkill

/-- Input `pair` and availability of the indicated auxiliary products. -/
structure Construction (R : Type v) [CommRing R] (N d : ℕ) (L C u y : R) where
  n : ℕ
  p : ℕ
  a : ℚ
  α : ℚ
  hs : N+1 < rank n d
  ha : 0 < a
  hα : 0 < α
  hp : 0 < p
  products : ∀ m : ℕ, 2 ≤ m → Nonempty (ProductData R N n d m p a α L C u y)

/-- Lemma `forbidden` under the classical geometric realization inputs.
The cycle C is square-zero by degree and L^d*u is nonzero by hard
Lefschetz. There are no assumptions about cancellation or continuity. -/
theorem forbidden (N d : ℕ) (L C u y : R) (hN : N < 2*d) (hd : d < N)
    (hp : L^(d+1)*u = 0) (hne : L^d*u ≠ 0) (hc : C^2 = 0)
    (he : C*u = y*(L^d*u)) (G : Construction R N d L C u y)
    (c : ℚ) (hc' : 0 < c) : y^2 ≠ algebraMap ℚ R (-c) := by
  intro hy
  obtain ⟨m,hm,kill⟩ := cancellation G.n d c G.a G.α G.p (by omega) hc' G.ha G.hα G.hp
  obtain ⟨P⟩ := G.products m hm
  exact impossible_length P hm hN hd G.hs hp hne hc he hy kill

/-- Classical inputs on each cycle and test vector of the indicated
degrees. The construction is required before imposing any eigenvalue
equation. -/
structure Realization {K : Type*} [Field K] (ρ : K →+* R)
    (N d : ℕ) (H : R) (cycles low : AddSubgroup R) : Prop where
  degree : ∀ C ∈ cycles, C^2 = 0
  hard : ∀ u ∈ low, u ≠ 0 → H^d*u ≠ 0
  bundles : ∀ C ∈ cycles, ∀ u ∈ low, u ≠ 0 → ∀ t : K,
    Nonempty (Construction R N d H C u (ρ t))

namespace Realization

variable {K : Type*} [Field K] [CharZero K] {N d : ℕ}
    {ρ : K →+* R} {H : R} {cycles low : AddSubgroup R}

/-- The exact argument list of the `SignProduct.forbidden` input. -/
theorem excludes (B : Realization ρ N d H cycles low) :
    N < 2*d → d < N →
    ∀ C ∈ cycles, ∀ u ∈ low, u ≠ 0 → H^(d+1)*u = 0 →
    ∀ t : K, C*u = ρ t * (H^d*u) → ∀ r : ℚ, r < 0 → t*t ≠ (r:K) := by
  intro hN hd C hC u hu hne hp t he r hr hsq
  obtain ⟨G⟩ := B.bundles _ hC _ hu hne t
  apply forbidden N d H C u (ρ t) hN hd hp (B.hard _ hu hne) (B.degree _ hC) he G
    (-r) (neg_pos.mpr hr)
  rw [sq, ← map_mul, hsq, neg_neg]
  exact ρ.map_rat_algebraMap r

/-- The specialization used in `Proper.Block.forbidden`. -/
theorem excludes_i (B : Realization ρ N d H cycles low) :
    N < 2*d → d < N →
    ∀ C ∈ cycles, ∀ u ∈ low, u ≠ 0 → H^(d+1)*u = 0 →
    ∀ t : K, C*u = ρ t * (H^d*u) → t*t ≠ -1 := by
  intro hN hd C hC u hu hne hp t he
  simpa only [Rat.cast_neg, Rat.cast_one] using
    B.excludes hN hd C hC u hu hne hp t he (-1) (neg_lt_zero.mpr one_pos)

end Realization
end Nilsson.Cyclic

#print axioms Nilsson.Cyclic.top_chern
#print axioms Nilsson.Cyclic.forbidden
#print axioms Nilsson.Cyclic.Realization.excludes
#print axioms Nilsson.Cyclic.Realization.excludes_i
