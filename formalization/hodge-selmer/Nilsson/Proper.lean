module

public import Nilsson.Hodge
public import Nilsson.Character
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Properness of the sum-of-squares cone

Lemma `proper` in real.tex. The auxiliary projective lines need only the
relations that each hyperplane squares to zero. We calculate the matrix units
by multiplication, construct the primitive eigenvector and use the external
geometric obstruction at a square root of −1.
-/

@[expose] public section
namespace Nilsson.Proper

open Finset
open Nilsson.Hodge

variable {S α : Type*} [CommRing S]

structure Lines (S α : Type*) [CommRing S] where
  z : α → S
  w : α → S
  zz : ∀ i, z i ^ 2 = 0
  ww : ∀ i, w i ^ 2 = 0

namespace Lines
variable (L : Lines S α)

def p (i : α) := L.z i * L.w i
def a (i : α) := L.z i + L.w i
def v (i : α) := L.z i - L.w i

theorem a_sq (i : α) : L.a i ^ 2 = 2 * L.p i := by
  rw [a, add_sq, L.zz, L.ww, p]
  ring

theorem v_sq (i : α) : L.v i ^ 2 = -2 * L.p i := by
  rw [v, sub_sq, L.zz, L.ww, p]
  ring

theorem av (i : α) : L.a i * L.v i = 0 := by
  rw [a, v, ← sq_sub_sq, L.zz, L.ww, sub_zero]

theorem zv (i : α) : L.z i * L.v i = -L.p i := by
  rw [v, mul_sub, ← sq, L.zz, zero_sub, p]

theorem pv (i : α) : L.p i * L.v i = 0 := by
  rw [p, mul_comm, v]
  calc
    _ = L.z i ^ 2 * L.w i - L.w i ^ 2 * L.z i := by ring
    _ = 0 := by rw [L.zz, L.ww, zero_mul, zero_mul, sub_zero]

theorem a_cube (i : α) : L.a i ^ 3 = 0 := by
  have hv : L.a i ^ 2 = -(L.v i ^ 2) := by rw [L.a_sq, L.v_sq]; ring
  rw [pow_succ', hv, mul_neg, sq, ← mul_assoc, L.av, zero_mul, neg_zero]

/-- The two top powers on any finite collection of pairs of lines. -/
theorem top (s : Finset α) :
    (∑ i ∈ s, L.a i)^(2*s.card) =
      ((2*s.card).factorial : S) * ∏ i ∈ s, L.p i ∧
    (∑ i ∈ s, L.a i)^(2*s.card+1) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let k := 2*s.card
    let B := ∑ j ∈ s, L.a j
    have ha : L.a i ^ (2+1) * 1 = 0 := by rw [mul_one, L.a_cube]
    have hb : B ^ (k+1) * 1 = 0 := by rw [mul_one]; exact ih.2
    rw [sum_insert hi, prod_insert hi, card_insert_of_notMem hi,
      show 2 * (s.card+1) = 2+k by dsimp [k]; omega]
    constructor
    · have hp := power_top _ _ _ _ _ ha hb
      rw [mul_one, mul_one, nsmul_eq_mul, L.a_sq] at hp
      have hf : (((2+k).choose 2 : S) * 2 * (k.factorial : S)) = ((2+k).factorial : S) := by
        have h := Nat.choose_mul_factorial_mul_factorial (n := 2+k) (k := 2) (by omega)
        rw [Nat.add_sub_cancel_left, show Nat.factorial 2 = 2 from rfl] at h
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → S) h
      rw [hp, ← hf]
      change _ * (_ * ((∑ j ∈ s, L.a j)^(2*s.card))) = _
      rw [ih.1]
      dsimp [k]
      ring
    · simpa only [mul_one] using power_beyond _ _ _ _ _ ha hb

variable [Fintype α] [DecidableEq α]

def polarization := ∑ i, L.a i

def except (i : α) := ∏ j ∈ univ.erase i, L.p j

theorem pair_power (i : α) (e : ℕ) (he : e = 2*(Fintype.card α - 1)) :
    L.polarization^e * L.v i = (e.factorial : S) * L.except i * L.v i ∧
    L.polarization^(e+1) * L.v i = 0 := by
  have h := L.top (univ.erase i)
  rw [card_erase_of_mem (mem_univ i), card_univ, ← he] at h
  have ha : L.a i ^ (0+1) * L.v i = 0 := by rw [pow_one, L.av]
  have hb : (∑ j ∈ univ.erase i, L.a j)^(e+1) * L.v i = 0 := by rw [h.2, zero_mul]
  rw [polarization, ← add_sum_erase univ L.a (mem_univ i)]
  constructor
  · have hp := power_top _ _ _ _ _ ha hb
    rw [zero_add, Nat.choose_zero_right, one_smul, pow_zero, one_mul, h.1] at hp
    exact hp
  · simpa only [zero_add] using power_beyond _ _ _ _ _ ha hb

/-- Auxiliary cycle C' for two distinct indices. The parameter q equals 1/2. -/
def edge (i j : α) (q : S) (e : ℕ) :=
  -(e.factorial : S) * q * L.v i * L.v j *
    ∏ k ∈ (univ.erase i).erase j, L.p k

theorem edge_symm (i j : α) (q : S) (e : ℕ) :
    L.edge i j q e = L.edge j i q e := by
  rw [edge, edge, erase_right_comm]
  ring

theorem edge_swap (i j : α) (h : i ≠ j) (q : S) (hq : q*2 = 1)
    (e : ℕ) (he : e = 2*(Fintype.card α - 1)) :
    L.edge i j q e * L.v i = L.polarization^e * L.v j := by
  rw [edge, (L.pair_power j e he).1, except, erase_right_comm,
    ← mul_prod_erase (univ.erase j) L.p (mem_erase.mpr ⟨h, mem_univ i⟩)]
  let d := ∏ k ∈ (univ.erase j).erase i, L.p k
  calc
    _ = -(e.factorial : S) * q * L.v i ^ 2 * L.v j * d := by dsimp [d]; ring
    _ = (q * 2) * ((e.factorial : S) * (L.p i * d) * L.v j) := by rw [L.v_sq]; ring
    _ = _ := by rw [hq, one_mul]

omit [Fintype α] in
theorem prod_kill (s : Finset α) (k : α) (hk : k ∈ s) :
    (∏ j ∈ s, L.p j) * L.v k = 0 := by
  rw [← prod_erase_mul s L.p hk, mul_assoc, L.pv, mul_zero]

theorem edge_kill (i j k : α) (hi : k ≠ i) (hj : k ≠ j) (q : S) (e : ℕ) :
    L.edge i j q e * L.v k = 0 := by
  rw [edge, mul_assoc, L.prod_kill _ _ (by simp [hi, hj]), mul_zero]

end Lines

variable {n : ℕ}

namespace Lines

variable (L : Lines S (Option (Fin n)))

theorem length_eq : 2*n = 2*(Fintype.card (Option (Fin n)) - 1) := by simp

def vector (t : S) (y : Fin n → S) :=
  t * L.v none + ∑ j, y j * L.v (some j)

theorem primitive (t : S) (y : Fin n → S) :
    L.polarization^(2*n+1) * L.vector t y = 0 := by
  have hx (i : Option (Fin n)) (c : S) :
      L.polarization^(2*n+1) * (c * L.v i) = 0 := by
    rw [mul_left_comm, (L.pair_power i _ length_eq).2, mul_zero]
  rw [vector, mul_add, mul_sum, hx, sum_eq_zero (fun j _ => hx (some j) (y j)), add_zero]

theorem vector_ne_zero (t : S) (ht : t*t = -1) (y : Fin n → S) (u : S)
    (hu : u * (∏ i, L.p i) ≠ 0) : u * L.vector t y ≠ 0 := by
  have hk (j : Fin n) : L.except none * (y j * L.v (some j)) = 0 := by
    rw [except, mul_left_comm, L.prod_kill _ _ (by simp), mul_zero]
  intro hv
  have h : u * (∏ i, L.p i) = (t * L.z none * L.except none) * (u * L.vector t y) := by
    rw [vector, mul_left_comm _ u, mul_assoc (t * _), mul_add, mul_sum,
      sum_eq_zero (fun j _ => hk j), add_zero,
      ← mul_prod_erase univ L.p (mem_univ none)]
    calc
      _ = u * ((t*t) * (L.z none * L.v none) * L.except none) := by rw [ht, L.zv, except]; ring
      _ = _ := by ring
  exact hu (by rw [h, hv, mul_zero])

theorem edge_vector (q : S) (hq : q*2 = 1) (t : S) (y : Fin n → S) (j : Fin n) :
    L.edge none (some j) q (2*n) * L.vector t y =
      L.polarization^(2*n) * (t * L.v (some j) + y j * L.v none) := by
  rw [vector, mul_add, mul_sum, sum_eq_single_of_mem j (mem_univ j)]
  · rw [mul_left_comm _ t, L.edge_swap _ _ (by simp) _ hq _ length_eq,
      mul_left_comm _ (y j), L.edge_symm,
      L.edge_swap _ _ (by simp) _ hq _ length_eq]
    ring
  intro i _ hi
  rw [mul_left_comm, L.edge_kill _ _ _ (by simp) (by simp [hi]), mul_zero]

/-- Matrix action on the eigenvector with components (t,y). -/
theorem star (q : S) (hq : q*2 = 1) (t : S) (ht : t*t = -1)
    (y : Fin n → S) (hy : ∑ j, y j * y j = -1) :
    (∑ j, y j * L.edge none (some j) q (2*n)) * L.vector t y =
      t * L.polarization^(2*n) * L.vector t y := by
  have term (j : Fin n) :
      y j * L.edge none (some j) q (2*n) * L.vector t y =
      L.polarization^(2*n) * (t * (y j * L.v (some j)) + y j * y j * L.v none) := by
    rw [mul_assoc, L.edge_vector q hq]
    ring
  rw [sum_mul]
  simp_rw [term]
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_mul, hy, ← ht, vector]
  ring

/-- Rational-cycle combination on the product. -/
def combined (C : Fin n → S) (q : S) (d : ℕ) :=
  (d+2*n).choose d • (∑ j, C j * L.edge none (some j) q (2*n))

theorem total_primitive (H u : S) (d : ℕ) (hu : H^(d+1) * u = 0)
    (t : S) (y : Fin n → S) :
    (H + L.polarization)^(d+2*n+1) * (u * L.vector t y) = 0 := by
  apply power_beyond
  · rw [← mul_assoc, hu, zero_mul]
  · rw [mul_left_comm, L.primitive, mul_zero]

theorem eigen (H u : S) (d : ℕ) (hu : H^(d+1) * u = 0)
    (q : S) (hq : q*2 = 1) (t : S) (ht : t*t = -1)
    (y C : Fin n → S) (hy : ∑ j, y j * y j = -1)
    (hC : ∀ j, C j * u = y j * (H^d * u)) :
    L.combined C q d * (u * L.vector t y) =
      t * ((H + L.polarization)^(d+2*n) * (u * L.vector t y)) := by
  have hH : H^(d+1) * (u * L.vector t y) = 0 := by rw [← mul_assoc, hu, zero_mul]
  have hA : L.polarization^(2*n+1) * (u * L.vector t y) = 0 := by
    rw [mul_left_comm, L.primitive, mul_zero]
  have term (j : Fin n) :
      C j * L.edge none (some j) q (2*n) * (u * L.vector t y) =
      (H^d * u) * ((y j * L.edge none (some j) q (2*n)) * L.vector t y) := by
    rw [mul_mul_mul_comm, hC]
    ring
  rw [power_top _ _ _ _ _ hH hA, combined, smul_mul_assoc, sum_mul]
  simp_rw [term]
  rw [← mul_sum, ← sum_mul, L.star q hq t ht y hy, nsmul_eq_mul, nsmul_eq_mul]
  ring

end Lines

variable {K A : Type*} [Field K] [CommRing A]

/-- Joint tests on B, with the basic product and degree data on
B × (ℙ¹)^(2(n+1)). The even classes and u are represented in one
commutative ring. For odd u this can be the square-zero extension of
even cohomology by the odd module, as u never multiplies another odd class. -/
structure BlockData (S : Type*) [CommRing S] (y : Fin n → K) where
  ρ : K →+* S
  N : ℕ
  d : ℕ
  lt : d < N
  gt : N < 2*d
  H : S
  u : S
  C : Fin n → S
  L : Lines S (Option (Fin n))
  kill : H^(d+1) * u = 0
  scalar : ∀ j, C j * u = ρ (y j) * (H^d * u)
  kun : u * (∏ i, L.p i) ≠ 0
  low : AddSubgroup S
  lowZ : ∀ c : K, ∀ i, ρ c * (u * L.z i) ∈ low
  lowW : ∀ c : K, ∀ i, ρ c * (u * L.w i) ∈ low
  cycles : ℕ → AddSubgroup S
  unit : 1 ∈ cycles 0
  q : S
  half : q * 2 = 1
  algHalf : q ∈ cycles 0
  algZ : ∀ i, L.z i ∈ cycles 1
  algW : ∀ i, L.w i ∈ cycles 1
  algC : ∀ j, C j ∈ cycles d
  cup : ∀ {i j : ℕ} {a b : S}, a ∈ cycles i → b ∈ cycles j → a*b ∈ cycles (i+j)

/-- The product data together with the primitive eigenvalue obstruction. -/
structure Block (S : Type*) [CommRing S] (y : Fin n → K)
    extends BlockData S y where
  forbidden : N + 2*(n+1) < 2*(d+2*n) → d+2*n < N + 2*(n+1) →
    ∀ D ∈ cycles (d+2*n), ∀ v ∈ low, v ≠ 0 →
    (H + L.polarization)^(d+2*n+1) * v = 0 →
    ∀ t : K, D * v = ρ t * ((H + L.polarization)^(d+2*n) * v) → t*t ≠ -1

namespace Block

variable {y : Fin n → K} (B : Block S y)

theorem product_degree (s : Finset (Option (Fin n))) :
    (∏ i ∈ s, B.L.p i) ∈ B.cycles (2*s.card) := by
  induction s using Finset.induction_on with
  | empty => simpa using B.unit
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, show 2*(s.card+1) = (1+1)+2*s.card by omega]
    exact B.cup (B.cup (B.algZ i) (B.algW i)) ih

theorem edge_degree (j : Fin n) : B.L.edge none (some j) B.q (2*n) ∈ B.cycles (2*n) := by
  have hv (i) : B.L.v i ∈ B.cycles 1 := (B.cycles 1).sub_mem (B.algZ i) (B.algW i)
  have hc : -((2*n).factorial : S) ∈ B.cycles 0 := by
    apply (B.cycles 0).neg_mem
    simpa only [nsmul_eq_mul, mul_one] using (B.cycles 0).nsmul_mem B.unit (2*n).factorial
  let s := (univ.erase (none : Option (Fin n))).erase (some j)
  have he : 0+0+1+1+2*s.card = 2*n := by
    dsimp [s]
    rw [card_erase_of_mem (by simp), card_erase_of_mem (by simp), card_univ,
      Fintype.card_option, Fintype.card_fin]
    have := j.isLt
    omega
  have hh := B.cup (B.cup (B.cup (B.cup hc B.algHalf) (hv none)) (hv (some j)))
    (B.product_degree s)
  rw [he] at hh
  exact hh

theorem cycle_degree : B.L.combined B.C B.q B.d ∈ B.cycles (B.d + 2*n) := by
  apply (B.cycles _).nsmul_mem
  apply (B.cycles _).sum_mem
  intro j _
  exact B.cup (B.algC j) (B.edge_degree j)

theorem vector_degree (t : K) :
    B.u * B.L.vector (B.ρ t) (B.ρ ∘ y) ∈ B.low := by
  have hv (c : K) (i) : B.u * (B.ρ c * B.L.v i) ∈ B.low := by
    rw [mul_left_comm, Lines.v, mul_sub, mul_sub]
    exact B.low.sub_mem (B.lowZ c i) (B.lowW c i)
  rw [Lines.vector, mul_add, mul_sum]
  exact B.low.add_mem (hv t none) (B.low.sum_mem (fun j _ => hv (y j) (some j)))

/-- Every nonempty simultaneous family avoids the forbidden sum. -/
theorem sum_ne_neg_one (B : Block S y) (hn : 0 < n) (t : K) (ht : t*t = -1) :
    ∑ j, y j * y j ≠ -1 := by
  intro he
  have ht' : B.ρ t * B.ρ t = -1 := by rw [← map_mul, ht, map_neg, map_one]
  have he' : ∑ j, (B.ρ ∘ y) j * (B.ρ ∘ y) j = -1 := by
    simpa only [map_sum, map_mul, map_neg, map_one, Function.comp_apply] using congrArg B.ρ he
  have hd := B.lt
  have hN := B.gt
  exact B.forbidden (by omega) (by omega) _ B.cycle_degree _ (B.vector_degree t)
    (B.L.vector_ne_zero _ ht' _ _ B.kun) (B.L.total_primitive _ _ _ B.kill _ _) t
    (B.L.eigen _ _ _ B.kill _ B.half _ ht' _ _ he' B.scalar) ht

end Block

/-- The product data may depend on the entire finite list of test values. -/
structure Joint (y : Fin n → K) where
  S : Type*
  [comm : CommRing S]
  block : Block S y

theorem finite_list (x : A) (hx : IsSumSq x) :
    ∃ (n : ℕ) (y : Fin n → A), ∑ j, y j * y j = x := by
  induction hx with
  | zero => exact ⟨0, Fin.elim0, by simp⟩
  | sq_add x _ ih =>
    obtain ⟨n, y, he⟩ := ih
    refine ⟨n+1, Fin.cons x y, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, he]

/-- Lemma `proper` from joint tests and the geometric obstruction on the
auxiliary products. The coefficient field contains a square root of −1. -/
theorem proper (f : A →+* K) (t : K) (ht : t*t = -1)
    (joint : ∀ (n : ℕ), 0 < n → ∀ y : Fin n → A, Nonempty (Joint (f ∘ y))) :
    ¬ IsSumSq (-1 : A) := by
  intro h
  obtain ⟨n, y, he⟩ := finite_list _ h
  have he' : ∑ j, (f ∘ y) j * (f ∘ y) j = -1 := by
    simpa only [map_sum, map_mul, map_neg, map_one, Function.comp_apply] using congrArg f he
  by_cases hn : n = 0
  · subst n
    simp at he'
  obtain ⟨J⟩ := joint n (by omega) y
  let := J.comm
  exact J.block.sum_ne_neg_one (by omega) t ht he'

/-- Lemma `proper` and Proposition `choice` together under the geometric inputs. -/
theorem real_character [Algebra ℚ A] (f : A →+* K) (t : K) (ht : t*t = -1)
    (joint : ∀ (n : ℕ), 0 < n → ∀ y : Fin n → A, Nonempty (Joint (f ∘ y)))
    (s : Set A) (hgen : Algebra.adjoin ℚ s = ⊤) (hbound : Character.TestBounds s) :
    Nonempty (A →+* ℝ) :=
  Character.real_character s hgen (proper f t ht joint) hbound

end Nilsson.Proper

#print axioms Nilsson.Proper.Lines.edge_swap
#print axioms Nilsson.Proper.Lines.eigen
#print axioms Nilsson.Proper.Block.sum_ne_neg_one
#print axioms Nilsson.Proper.proper
#print axioms Nilsson.Proper.real_character
