module

public import Nilsson.Hodge
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Sparse Chern polynomial of the cycle of projective lines

Equations `coeff` and `permanent` of signs.tex. We keep the actual operators
and vector in a commutative computation ring throughout. The rank s of
each bundle is n+1+d. Thus n=s−d−1 and l=2s−d−1.
-/

@[expose] public section
namespace Nilsson.Cyclic

open Finset
open Nilsson.Hodge

variable {S I : Type*} [CommRing S]

/-- Equality through terms containing only one incident line. -/
def Jet (w v x a b c : S) : Prop := ∃ r : S, x = a+b*w+c*v+r*w*v

namespace Jet

variable {w v x a b c y e f g : S}

theorem mul (p : Jet w v x a b c) (q : Jet w v y e f g) (hw : w^2 = 0) (hv : v^2 = 0) :
    Jet w v (x*y) (a*e) (a*f+b*e) (a*g+c*e) := by
  obtain ⟨r, rfl⟩ := p
  obtain ⟨s, rfl⟩ := q
  refine ⟨a*s+r*e+b*g+c*f, ?_⟩
  let z := a*e+(a*f+b*e)*w+(a*g+c*e)*v+(a*s+r*e+b*g+c*f)*w*v
  calc
    _ = z + (b*f+(b*s+r*f)*v+r*s*v^2)*w^2 + (c*g+(c*s+r*g)*w)*v^2 := by dsimp [z]; ring
    _ = _ := by rw [hw, hv, mul_zero, mul_zero, add_zero, add_zero]

theorem scalar (p : Jet w v x a b c) (k : S) :
    Jet w v (k*x) (k*a) (k*b) (k*c) := by
  obtain ⟨r, rfl⟩ := p
  exact ⟨k*r, by ring⟩

theorem add (p : Jet w v x a b c) (q : Jet w v y e f g) :
    Jet w v (x+y) (a+e) (b+f) (c+g) := by
  obtain ⟨r, rfl⟩ := p
  obtain ⟨s, rfl⟩ := q
  exact ⟨r+s, by ring⟩

theorem power (hw : w^2 = 0) (hv : v^2 = 0) (U A B : S) (n : ℕ) :
    Jet w v ((U+A*w+B*v)^(n+1)) (U^(n+1))
      (((n+1:ℕ):S)*U^n*A) (((n+1:ℕ):S)*U^n*B) := by
  have one : Jet w v (U+A*w+B*v) U A B := ⟨0, by ring⟩
  induction n with
  | zero => simpa using one
  | succ n ih =>
    rw [pow_succ _ (n+1), pow_succ U (n+1)]
    convert ih.mul one hw hv using 1 <;> push_cast <;> ring

end Jet

def rank (n d : ℕ) := n+1+d
def len (n d : ℕ) := n+n+d+1

def factor (n d : ℕ) (T c : S) := T^(rank n d) + c*T^(n+1)

def edge (n d : ℕ) (U c w v A A' B B' : S) :=
  factor n d (U+A*w+B*v) c * factor n d (U+A'*w+B'*v) (-c)

def deriv (n d : ℕ) (U c A A' : S) :=
  (rank n d:S)*(A+A')*U^(d+len n d) - (d:S)*(A-A')*c*U^(len n d)

theorem cross (n d : ℕ) (U c A A' : S) (hc : c^2 = 0) :
    (U^(rank n d) + c*U^(n+1)) *
        (((rank n d:S)*U^(n+d)*A') + -c*(((n+1:ℕ):S)*U^n*A')) +
      (((rank n d:S)*U^(n+d)*A) + c*(((n+1:ℕ):S)*U^n*A)) *
        (U^(rank n d) + -c*U^(n+1)) =
    deriv n d U c A A' := by
  calc
    _ = deriv n d U c A A' - c^2 * (((n+1:ℕ):S) * (A+A') * U^(n+n+1)) := by
      unfold deriv rank len
      simp only [pow_add, pow_one, Nat.cast_add, Nat.cast_one]
      ring
    _ = _ := by rw [hc, zero_mul, sub_zero]

/-- The actual paired top Chern factors modulo the mixed term, including
the factor d (rather than the rank) in the antisymmetric derivative. -/
theorem edge_jet (n d : ℕ) (U c w v A A' B B' : S)
    (hc : c^2 = 0) (hw : w^2 = 0) (hv : v^2 = 0) :
    Jet w v (edge n d U c w v A A' B B') (U^(d+len n d+1))
      (deriv n d U c A A') (deriv n d U c B B') := by
  have jet (C x y : S) :
      Jet w v (factor n d (U+x*w+y*v) C) (U^(rank n d)+C*U^(n+1))
        (((rank n d:S)*U^(n+d)*x) + C*(((n+1:ℕ):S)*U^n*x))
        (((rank n d:S)*U^(n+d)*y) + C*(((n+1:ℕ):S)*U^n*y)) := by
    unfold factor
    rw [show rank n d = n+d+1 by unfold rank; omega]
    exact (Jet.power hw hv U x y (n+d)).add ((Jet.power hw hv U x y n).scalar C)
  have he := (jet c A B).mul (jet (-c) A' B') hw hv
  have hbase : (U^(rank n d)+c*U^(n+1)) * (U^(rank n d)+ -c*U^(n+1)) =
      U^(d+len n d+1) := by
    calc
      _ = U^(rank n d + rank n d) - c^2 * (U^(n+1))^2 := by rw [pow_add]; ring
      _ = _ := by
        rw [hc, zero_mul, sub_zero, show rank n d + rank n d = d+len n d+1 by
          unfold rank len; omega]
  rw [hbase, cross n d _ _ _ _ hc, cross n d _ _ _ _ hc] at he
  exact he

def D (n d : ℕ) (a : S) := (rank n d:S)*((d+len n d).choose d : S)*a^d

def F (D E y A B : S) := D*(A+B)-E*(A-B)*y

theorem deriv_action (n d : ℕ) (a α H z C y u A B : S)
    (hh : H^(d+1)*u = 0) (hz : z^(len n d+1) = 0) (hC : C*u = y*(H^d*u)) :
    deriv n d (a*H+z) (α*C) A B * u =
      F (D n d a) ((d:S)*α) y A B * (H^d*z^(len n d)) * u := by
  have hx : (a*H)^(d+1)*u = 0 := by rw [mul_pow, mul_assoc, hh, mul_zero]
  have hw : z^(len n d+1)*u = 0 := by rw [hz, zero_mul]
  have hv : (a*H)^(0+1)*(C*u) = 0 := by
    rw [pow_one, hC, mul_left_comm _ y, ← mul_assoc (a*H), mul_assoc a, ← pow_succ',
      mul_assoc a, hh, mul_zero, mul_zero]
  have hz' : z^(len n d+1)*(C*u) = 0 := by rw [hz, zero_mul]
  have hv' := power_top _ _ _ _ _ hv hz'
  rw [zero_add, Nat.choose_zero_right, one_nsmul, pow_zero, one_mul, hC] at hv'
  rw [deriv, sub_mul, mul_assoc (_ * (A+B)), power_top _ _ _ _ _ hx hw,
    nsmul_eq_mul, mul_pow, F, D]
  calc
    _ = (rank n d:S)*(A+B)*(((d+len n d).choose d:S)*(a^d*H^d*z^(len n d)*u)) -
      (d:S)*(A-B)*α*((a*H+z)^(len n d)*(C*u)) := by ring
    _ = _ := by rw [hC, hv']; ring

/-- Operator identity on the primitive vector, retaining the mixed-line
remainder for the global product. -/
theorem edge_action (n d : ℕ) (a α H z C y u w v A A' B B' : S)
    (hh : H^(d+1)*u = 0) (hz : z^(len n d+1) = 0) (hC : C*u = y*(H^d*u))
    (hc : C^2 = 0) (hw : w^2 = 0) (hv : v^2 = 0) :
    ∃ r, edge n d (a*H+z) (α*C) w v A A' B B' * u =
      ((F (D n d a) ((d:S)*α) y A A' * (H^d*z^(len n d)) + r*v)*w +
       F (D n d a) ((d:S)*α) y B B' * (H^d*z^(len n d))*v)*u := by
  obtain ⟨r, hr⟩ := edge_jet n d (a*H+z) (α*C) w v A A' B B'
    (by rw [mul_pow, hc, mul_zero]) hw hv
  have hk := power_beyond (a*H) z u d (len n d)
    (by rw [mul_pow, mul_assoc, hh, mul_zero]) (by rw [hz, zero_mul])
  refine ⟨r, ?_⟩
  rw [hr, add_mul, add_mul, add_mul, hk, zero_add, mul_right_comm _ w u, mul_right_comm _ v u,
    deriv_action _ _ _ _ _ _ _ _ _ _ _ hh hz hC,
    deriv_action _ _ _ _ _ _ _ _ _ _ _ hh hz hC]
  ring

theorem prod_action (s : Finset I) (f g : I → S) (u : S)
    (h : ∀ i, f i * u = g i * u) :
    (∏ i ∈ s, f i) * u = (∏ i ∈ s, g i) * u := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj, mul_assoc, ih, mul_left_comm, h j, mul_left_comm,
      ← mul_assoc]

variable [Fintype I] [DecidableEq I] [Nonempty I]

def TransitiveCycle (τ : Equiv.Perm I) := ∀ i j, ∃ k : ℕ, (τ^[k]) i = j

theorem rotate_cycle (m : ℕ) [NeZero m] : TransitiveCycle (finRotate m) := by
  intro i j
  refine ⟨(j-i).val, ?_⟩
  rw [← finCycle_eq_finRotate_iterate]
  change i+(j-i) = j
  exact add_sub_cancel .. 

omit [Nonempty I] in
theorem cut {τ : Equiv.Perm I} (hc : TransitiveCycle τ)
    (s : Finset I) (h0 : s ≠ ∅) (h1 : s ≠ univ) :
    ∃ i ∉ s, τ i ∈ s := by
  obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.mpr h0
  by_contra! h
  apply h1
  apply eq_univ_of_forall
  intro i
  by_contra hi
  have hn : ∀ k : ℕ, (τ^[k]) i ∉ s := by
    intro k
    induction k with
    | zero => exact hi
    | succ k ih => rw [Function.iterate_succ_apply']; exact h _ ih
  obtain ⟨k, hk⟩ := hc i j
  exact hn k (hk.symm ▸ hj)

/-- The sparse expansion as a ring identity. Collisions kill the monomial
itself because the projective-line classes square to zero. -/
theorem permanent {τ : Equiv.Perm I} (hc : TransitiveCycle τ)
    (w A B : I → S) (hw : ∀ i, w i ^ 2 = 0) :
    (∏ i, (A i * w i + B i * w (τ i))) =
      ((∏ i, A i) + ∏ i, B i) * ∏ i, w i := by
  rw [Finset.prod_add]
  let term (s : Finset I) := (∏ i ∈ s, A i * w i) * ∏ i ∈ univ \ s, B i * w (τ i)
  have he : (∅ : Finset I) ≠ univ := univ_nonempty.ne_empty.symm
  have hs : ({univ, ∅} : Finset (Finset I)) ⊆ univ.powerset := by simp
  have hh : ∑ s ∈ univ.powerset, term s = ∑ s ∈ {univ, ∅}, term s := by
    symm
    apply sum_subset hs
    intro s _ h
    obtain ⟨i, hi, hτ⟩ := cut hc s (by intro h0; simp [h0] at h) (by intro h1; simp [h1] at h)
    unfold term
    rw [← mul_prod_erase s _ hτ,
      ← mul_prod_erase (univ \ s) _ (mem_sdiff.mpr ⟨mem_univ i, hi⟩)]
    generalize (∏ j ∈ s.erase (τ i), A j * w j) = a
    generalize (∏ j ∈ (univ \ s).erase i, B j * w (τ j)) = b
    calc
      _ = A (τ i) * a * B i * b * w (τ i)^2 := by ring
      _ = 0 := by rw [hw, mul_zero]
  change ∑ s ∈ univ.powerset, term s = _
  rw [hh, sum_pair he.symm]
  simp only [term, sdiff_self, bot_eq_empty, sdiff_empty, prod_empty, mul_one, one_mul, prod_mul_distrib]
  rw [Equiv.prod_comp τ w, add_mul]

theorem permanent_mixed {τ : Equiv.Perm I} (hc : TransitiveCycle τ)
    (w A B r : I → S) (hw : ∀ i, w i ^ 2 = 0) :
    (∏ i, ((A i + r i * w (τ i)) * w i + B i * w (τ i))) =
      ((∏ i, A i) + ∏ i, B i) * ∏ i, w i := by
  rw [permanent hc w (fun i => A i + r i * w (τ i)) B hw, add_mul, add_mul]
  congr 1
  apply prod_action
  intro i
  have h : w (τ i) * ∏ j, w j = 0 := by
    rw [← mul_prod_erase univ w (mem_univ (τ i)), ← mul_assoc, ← sq, hw, zero_mul]
  rw [add_mul, mul_assoc (r i), h, mul_zero, add_zero]

/-- Unperturbed Chern polynomial with both incident line parameters. -/
def sparse (τ : Equiv.Perm I) (n d : ℕ) (a α : S)
    (H z C w A A' B B' : I → S) :=
  ∏ i, edge n d (a*H i+z i) (α*C i) (w i) (w (τ i)) (A i) (A' i) (B i) (B' i)

def full (n d : ℕ) (H z w : I → S) :=
  (∏ i, H i ^ d * z i ^ len n d) * ∏ i, w i

/-- The full sparse formula on the exterior product vector. -/
theorem sparse_action {τ : Equiv.Perm I} (ht : TransitiveCycle τ)
    (n d : ℕ) (a α y u : S) (H z C w A A' B B' : I → S)
    (hh : ∀ i, H i ^ (d+1)*u = 0) (hz : ∀ i, z i ^ (len n d+1) = 0)
    (hC : ∀ i, C i * u = y*(H i ^ d*u)) (hc : ∀ i, C i ^ 2 = 0)
    (hw : ∀ i, w i ^ 2 = 0) :
    sparse τ n d a α H z C w A A' B B' * u =
      ((∏ i, F (D n d a) ((d:S)*α) y (A i) (A' i)) +
        ∏ i, F (D n d a) ((d:S)*α) y (B i) (B' i)) * (full n d H z w * u) := by
  choose r hr using fun i => edge_action n d a α (H i) (z i) (C i) y u (w i) (w (τ i))
    (A i) (A' i) (B i) (B' i) (hh i) (hz i) (hC i) (hc i) (hw i) (hw (τ i))
  let p := fun i => H i ^ d * z i ^ len n d
  let f := F (D n d a) ((d:S)*α) y
  let L := fun i => f (A i) (A' i) * p i
  let R := fun i => f (B i) (B' i) * p i
  let g := fun i => (L i + r i*w (τ i))*w i + R i*w (τ i)
  rw [sparse, prod_action univ _ g u hr]
  unfold g
  rw [permanent_mixed ht w L R r hw]
  unfold L R p f full
  simp only [prod_mul_distrib]
  ring

end Nilsson.Cyclic

#print axioms Nilsson.Cyclic.edge_action
#print axioms Nilsson.Cyclic.permanent_mixed
#print axioms Nilsson.Cyclic.sparse_action
