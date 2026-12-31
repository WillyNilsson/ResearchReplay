module

public import Nilsson.Cyclic
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Algebra.Field
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Top-degree extraction with a perturbation parameter

Every homogeneous expression of the top total degree is a multiple of the
top monomial on the primitive vector. The scalar is tracked by two rational
coordinates continuous at zero. No topology on the computation ring is used.
-/

@[expose] public section
namespace Nilsson.Cyclic

open Finset

variable {S I J : Type*} [CommRing S] [Algebra ℚ S]
local notation "ι" => algebraMap ℚ S

def coord (y : S) (a b : ℚ) : S := ι a + ι b * y

theorem coord_mul (y : S) (c : ℚ) (hy : y^2 = ι (-c)) (a b d e : ℚ) :
    coord y a b * coord y d e = coord y (a*d-c*b*e) (a*e+b*d) := by
  simp only [coord, map_add, map_sub, map_mul]
  calc
    _ = ι a * ι d + ι b * ι e * y^2 + (ι a * ι e + ι b * ι d)*y := by ring
    _ = _ := by rw [hy, map_neg]; ring

theorem coord_zero (y : S) (c : ℚ) (hc : 0 < c) (hy : y^2 = ι (-c))
    (v : S) (hv : v ≠ 0) (a b : ℚ) (h : coord y a b * v = 0) : a = 0 ∧ b = 0 := by
  have hh : ι (a^2+c*b^2) * v = 0 := by
    have H := congrArg (coord y a (-b) * ·) h
    change coord y a (-b) * (coord y a b * v) = _ at H
    rw [← mul_assoc, coord_mul _ _ hy, show a*a-c*(-b)*b = a^2+c*b^2 by ring,
      show a*b+(-b)*a = 0 by ring, coord, map_zero, zero_mul, add_zero, mul_zero] at H
    exact H
  have he : a^2+c*b^2 = 0 := by
    by_contra hn
    apply hv
    have H := congrArg (ι (a^2+c*b^2)⁻¹ * ·) hh
    simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul, mul_zero] using H
  have ⟨ha,hb⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg a) (mul_nonneg hc.le (sq_nonneg b))).mp he
  exact ⟨(pow_eq_zero_iff two_ne_zero).mp ha,
    (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp hb).resolve_left hc.ne')⟩

theorem coord_unique (y : S) (c : ℚ) (hc : 0 < c) (hy : y^2 = ι (-c))
    (v : S) (hv : v ≠ 0) (a b d e : ℚ) (h : coord y a b * v = coord y d e * v) :
    a = d ∧ b = e := by
  have hh : coord y (a-d) (b-e) * v = 0 := by
    rw [show coord y (a-d) (b-e) = coord y a b - coord y d e by
      simp only [coord, map_sub]; ring, sub_mul, h, sub_self]
  simpa only [sub_eq_zero] using coord_zero y c hc hy v hv _ _ hh

variable [Fintype I]

/-- Homogeneity is recorded by a finite sum of monomials with continuous
quadratic-field coefficients. The inductive type is a predicate on the
*evaluated* expression, so no freeness assumption on the variables is needed. -/
inductive Form (V : I → S) (y : S) (k : ℕ) : (ℚ → S) → Prop
  | mono (e : I → ℕ) (degree : ∑ i, e i = k) (a b : ℚ → ℚ)
      (ha : ContinuousAt a 0) (hb : ContinuousAt b 0) :
      Form V y k (fun t => coord y (a t) (b t) * ∏ i, V i ^ e i)
  | add {f g} : Form V y k f → Form V y k g → Form V y k (fun t => f t + g t)

namespace Form
variable {V : I → S} {c : ℚ} {y : S} {k l : ℕ} {f g : ℚ → S}

theorem scalar (V : I → S) (y : S) (a b : ℚ → ℚ)
    (ha : ContinuousAt a 0) (hb : ContinuousAt b 0) :
    Form V y 0 (fun t => coord y (a t) (b t)) := by
  simpa using Form.mono (V := V) (y := y) (k := 0) (fun _ => 0) (by simp) a b ha hb

theorem rational (V : I → S) (y : S) (a : ℚ → ℚ) (ha : ContinuousAt a 0) :
    Form V y 0 (fun t => ι (a t)) := by
  simpa [coord] using scalar V y a (fun _ => 0) ha continuousAt_const

theorem const (V : I → S) (y : S) (a : ℚ) :
    Form V y 0 (fun _ => ι a) := rational V y _ continuousAt_const

theorem root (V : I → S) (y : S) : Form V y 0 (fun _ => y) := by
  simpa [coord] using scalar V y (fun _ => 0) (fun _ => 1) continuousAt_const continuousAt_const

theorem var (V : I → S) (y : S) (j : I) : Form V y 1 (fun _ => V j) := by
  classical
  simpa [coord] using Form.mono (V := V) (y := y) (k := 1) (fun i => if i = j then 1 else 0)
    (by simp) (fun _ => 1) (fun _ => 0) continuousAt_const continuousAt_const

theorem mul (p : Form V y k f) (q : Form V y l g) (hy : y^2 = ι (-c)) :
    Form V y (k+l) (fun t => f t * g t) := by
  induction p with
  | add _ _ h₁ h₂ =>
    simp only [add_mul]
    exact h₁.add h₂
  | mono e he a b ha hb =>
    induction q with
    | add _ _ h₁ h₂ =>
      simp only [mul_add]
      exact h₁.add h₂
    | mono r hr d m hd hm =>
      have deg : ∑ i, (e i + r i) = k+l := by rw [sum_add_distrib, he, hr]
      convert Form.mono (V := V) (y := y) _ deg
        (fun t => a t*d t-c*b t*m t) (fun t => a t*m t + b t*d t)
        ((ha.mul hd).sub ((continuousAt_const.mul hb).mul hm)) ((ha.mul hm).add (hb.mul hd)) using 1
      funext t
      simp only [pow_add, prod_mul_distrib]
      rw [mul_mul_mul_comm, coord_mul _ _ hy]

theorem pow (p : Form V y k f) (hy : y^2 = ι (-c)) (n : ℕ) :
    Form V y (n*k) (fun t => f t ^ n) := by
  induction n with
  | zero => simpa using const V y 1
  | succ n ih =>
    simp only [Nat.succ_mul, pow_succ]
    exact ih.mul p hy

theorem sum (s : Finset J) (p : J → ℚ → S) (hp : ∀ j, Form V y k (p j))
    (nonempty : s.Nonempty) : Form V y k (fun t => ∑ j ∈ s, p j t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at nonempty
  | @insert j s hj ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · simpa [h] using hp j
    simp only [sum_insert hj]
    exact (hp j).add (ih h)

theorem product (s : Finset J) (p : J → ℚ → S) (hp : ∀ j, Form V y k (p j))
    (hy : y^2 = ι (-c)) : Form V y (s.card*k) (fun t => ∏ j ∈ s, p j t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const V y 1
  | @insert j s hj ih =>
    simp only [prod_insert hj, card_insert_of_notMem hj, Nat.succ_mul]
    rw [add_comm]
    exact (hp j).mul ih hy

theorem top (p : Form V y k f) (cap : I → ℕ) (hk : ∑ i, cap i = k)
    (u : S) (hkill : ∀ i, V i ^ (cap i+1) * u = 0) :
    ∃ a b : ℚ → ℚ, ContinuousAt a 0 ∧ ContinuousAt b 0 ∧
      ∀ t, f t * u = coord y (a t) (b t) * ((∏ i, V i ^ cap i)*u) := by
  classical
  induction p with
  | add _ _ ih jh =>
    obtain ⟨a,b,ha,hb,h⟩ := ih
    obtain ⟨d,e,hd,he,g⟩ := jh
    refine ⟨_,_,ha.add hd,hb.add he,fun t => ?_⟩
    rw [add_mul, h, g]
    simp only [coord, Pi.add_apply, map_add]
    ring
  | mono e he a b ha hb =>
    by_cases h : ∀ i, e i ≤ cap i
    · have hEq : e = cap := by
        funext i
        by_contra hi
        have hlt : ∑ j, e j < ∑ j, cap j := Finset.sum_lt_sum (fun j _ => h j)
          ⟨i, mem_univ i, lt_of_le_of_ne (h i) hi⟩
        omega
      subst e
      exact ⟨a, b, ha, hb, fun t => mul_assoc ..⟩
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hd := pow_mul_eq_zero_of_le (show cap i+1 ≤ e i by omega) (hkill i)
    refine ⟨fun _ => 0, fun _ => 0, continuousAt_const, continuousAt_const, fun t => ?_⟩
    rw [mul_assoc, ← prod_erase_mul univ (fun j => V j ^ e j) (mem_univ i), mul_assoc,
      hd, mul_zero, mul_zero]
    simp [coord]

end Form
/-- Uniform shift added to every edge. -/
def shift (H z w : I → S) := ∑ i, (H i + z i + w i)

/-- The Chern polynomial with an equal positive twist on every factor. -/
def perturb (τ : Equiv.Perm I) (n d : ℕ) (a α : ℚ)
    (H z C w : I → S) (A A' B B' : I → ℚ) (t : ℚ) :=
  ∏ i, edge n d (ι a * H i + z i + ι t * shift H z w) (ι α*C i)
    (w i) (w (τ i)) (ι (A i)) (ι (A' i)) (ι (B i)) (ι (B' i))

omit [Algebra ℚ S] in
theorem replace_cycle (n d : ℕ) (U c c' w v A A' B B' u : S) (h : c*u = c'*u) :
    edge n d U c w v A A' B B' * u = edge n d U c' w v A A' B B' * u := by
  have he (T e e' : S) (hh : e*u = e'*u) :
      factor n d T e * u = factor n d T e' * u := by
    rw [factor, factor, add_mul, add_mul, mul_right_comm e, hh, mul_right_comm e']
  rw [edge, edge, mul_assoc, he _ _ _ (show -c*u = -c'*u by rw [neg_mul, neg_mul, h]),
    mul_left_comm, he _ _ _ h, mul_left_comm, mul_assoc]

theorem factor_form {V : J → S} [Fintype J] {y : S} {c : ℚ}
    (hy : y^2 = ι (-c)) (n d : ℕ) {T W : ℚ → S}
    (hT : Form V y 1 T) (hW : Form V y d W) :
    Form V y (rank n d) (fun t => factor n d (T t) (W t)) := by
  have ha := hT.pow hy (rank n d)
  have hb := hW.mul (hT.pow hy (n+1)) hy
  rw [mul_one] at ha
  rw [mul_one, add_comm d, ← rank] at hb
  exact ha.add hb

variable [Nonempty I]

def vars (H z w : I → S) : I ⊕ I ⊕ I → S := Sum.elim H (Sum.elim z w)

def caps (I : Type*) (n d : ℕ) : I ⊕ I ⊕ I → ℕ :=
  Sum.elim (fun _ => d) (Sum.elim (fun _ => len n d) (fun _ => 1))

theorem perturbed_top (τ : Equiv.Perm I) (n d : ℕ) (a α : ℚ)
    (H z C w : I → S) (A A' B B' : I → ℚ) (u y : S) (c : ℚ)
    (hy : y^2 = ι (-c)) (hh : ∀ i, H i ^ (d+1)*u = 0)
    (hz : ∀ i, z i ^ (len n d+1) = 0) (hw : ∀ i, w i ^ 2 = 0)
    (hC : ∀ i, C i * u = y*(H i ^ d*u)) :
    ∃ r s : ℚ → ℚ, ContinuousAt r 0 ∧ ContinuousAt s 0 ∧
      ∀ t, perturb τ n d a α H z C w A A' B B' t * u =
        coord y (r t) (s t) * (full n d H z w * u) := by
  let V := vars H z w
  let U := fun i t => ι a * H i + z i + ι t * shift H z w
  let W := fun i => ι α * (y * H i ^ d)
  let Q := fun i t => edge n d (U i t) (W i)
    (w i) (w (τ i)) (ι (A i)) (ι (A' i)) (ι (B i)) (ι (B' i))
  have hH (i) : Form V y 1 (fun _ => H i) := Form.var V y (.inl i)
  have hZ (i) : Form V y 1 (fun _ => z i) := Form.var V y (.inr (.inl i))
  have hW (i) : Form V y 1 (fun _ => w i) := Form.var V y (.inr (.inr i))
  have lin (r : ℚ → ℚ) (hr : ContinuousAt r 0) (x : S)
      (hx : Form V y 1 (fun _ => x)) : Form V y 1 (fun t => ι (r t) * x) :=
    (Form.rational V y r hr).mul hx hy
  have sh : Form V y 1 (fun _ => shift H z w) :=
    Form.sum univ (fun i _ => H i+z i+w i) (fun i => ((hH i).add (hZ i)).add (hW i))
      univ_nonempty
  have hU (i) : Form V y 1 (U i) :=
    ((lin (fun _ => a) continuousAt_const _ (hH i)).add (hZ i)).add
      (lin id continuousAt_id _ sh)
  have hT (i) (p q : ℚ) :
      Form V y 1 (fun t => U i t + ι p * w i + ι q * w (τ i)) :=
    ((hU i).add (lin (fun _ => p) continuousAt_const _ (hW i))).add
      (lin (fun _ => q) continuousAt_const _ (hW (τ i)))
  have hD (i) (p : ℚ) : Form V y d (fun _ => ι p * (y * H i ^ d)) := by
    have hh' := (Form.const V y p).mul ((Form.root V y).mul ((hH i).pow hy d) hy) hy
    simpa only [zero_add, mul_one] using hh'
  have hQ (i) : Form V y (rank n d + rank n d) (Q i) := by
    have hn : Form V y d (fun _ => -W i) := by
      simpa only [map_neg, neg_mul, W] using hD i (-α)
    exact (factor_form hy n d (hT i (A i) (B i)) (hD i α)).mul
      (factor_form hy n d (hT i (A' i) (B' i)) hn) hy
  have hk : ∑ i, caps I n d i = (univ : Finset I).card * (rank n d + rank n d) := by
    simp only [Fintype.sum_sum_type, caps, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ,
      smul_eq_mul, rank, len]
    ring
  have kill : ∀ i, V i ^ (caps I n d i+1) * u = 0 := by
    rintro (i | i | i)
    · exact hh i
    · exact (show z i ^ (len n d+1)*u = 0 by rw [hz, zero_mul])
    · change w i ^ 2 * u = 0
      rw [hw, zero_mul]
  obtain ⟨r, s, hr, hs, he⟩ := (Form.product univ Q hQ hy).top _ hk _ kill
  have hf : (∏ i, V i ^ caps I n d i) = full n d H z w := by
    simp only [Fintype.prod_sum_type, V, vars, caps, Sum.elim_inl, Sum.elim_inr, pow_one,
      full, prod_mul_distrib, mul_assoc]
  refine ⟨r,s,hr,hs, fun t => ?_⟩
  rw [← hf, ← he t]
  apply prod_action
  intro i
  exact replace_cycle _ _ _ _ _ _ _ _ _ _ _ _ (by
    dsimp [W]; rw [mul_assoc, hC, mul_assoc, mul_assoc])

end Nilsson.Cyclic

#print axioms Nilsson.Cyclic.Form.top
#print axioms Nilsson.Cyclic.perturbed_top
