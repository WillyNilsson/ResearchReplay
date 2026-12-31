/-
  MQSite: the marked-site conditional expectation identity.

  Manuscript statement (Section "Conditional averaging on lists"), for one group i
  and one output site l:
     (R_t W)_{i,l}(S) = t^{-2} E[ B_i B_{i,l} W_{i,l}(T) | S ].
  The input is masked before averaging and the output is masked after averaging.
  T is generated from S as follows. With probability t (B_i = 1) the size N_i is
  copied, and each site independently copies its draw with probability t
  (indicator B_{i,l}) or redraws it from its size-dependent law. Otherwise
  (B_i = 0) the whole group is resampled.
  R_0 retains in component (i,l) the conditional expectation of the masked input
  given only (N_i, X_{i,l}).

  Formalized here, with a single group and its potential sites `Fin m`:
  * `jointExpect`: the explicit joint law of (B_i, B_{i,l}, T) given S = (n, x).
  * `jointExpect_marginal` (consistency): forgetting the indicators gives the
    group retention kernel of MQNoise (copy size w.p. t and apply site noise,
    else resample everything). This kernel is reproduced locally as `groupRetain`.
  * `jointExpect_marked` and `Rt_eq` (the marked identity): for t ≠ 0, the factor
    t^{-2} cancels both retention probabilities, P(B_i = 1) = t and
    P(B_{i,l} = 1) = t. Then R_t W(S) = outMask(S) * E[inMask·W (T')], where T'
    copies the size and site l deterministically, and the other sites still
    retain with probability t.
  * Mask cancellation:
    - `Rt_congr`: R_t depends on (inMask, W) only through inMask·W.
    - `Rt_inMask_idem`: an idempotent input mask applied twice cancels.
    - `Rt_outMask_idem`: an idempotent output mask applied twice cancels.
    - `Rt_inactive`: inactive output sites give zero.
  * The t = 0 specialization is R_0. `copyExpect_zero_local` shows it depends
    only on (n, x_l). `copyExpect_zero_tower` gives the defining identity
    E[F·1{X_l = x_l} | N = n] = p(x_l)·R_0F. `copyExpect_zero_one` gives
    normalization. `copyExpect_zero_condExp` gives the ratio formula of the
    conditional expectation. `R0_masked_condExp` is the masked version.

  Remaining (not formalized):
  * the other groups and the auxiliary input offsets, which are independent and
    integrate out;
  * the cost bound |coefficient| = t^{-2} for masks of modulus ≤ 1;
  * the convergence R_t → R_0.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MQSite

open Finset

/-- One-site kernel: copy with probability `t`, else draw fresh from `p` (as in MQNoise). -/
def siteKer {β : Type*} [DecidableEq β] (t : ℝ) (p : β → ℝ) (a b : β) : ℝ :=
  t * (if a = b then 1 else 0) + (1 - t) * p b

/-- Bernoulli(t) weight. -/
def bern (t : ℝ) (c : Bool) : ℝ := if c then t else 1 - t

/-- Indicator of a Boolean. -/
def ind (c : Bool) : ℝ := if c then 1 else 0

theorem bern_true (t : ℝ) : bern t true = t := by unfold bern; exact if_pos rfl
theorem bern_false (t : ℝ) : bern t false = 1 - t := by
  unfold bern; exact if_neg (show ¬ (false = true) by decide)
theorem ind_true : ind true = 1 := by unfold ind; exact if_pos rfl
theorem ind_false : ind false = 0 := by
  unfold ind; exact if_neg (show ¬ (false = true) by decide)

theorem siteKer_zero {β : Type*} [DecidableEq β] (p : β → ℝ) (a b : β) :
    siteKer 0 p a b = p b := by unfold siteKer; ring

variable {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

/-- Per-site kernel given the marker `c = B_{i,l}`. At the marked site `l`, it copies
if `c` holds and draws fresh otherwise. The other sites use the copy/fresh noise. -/
def markKer (t : ℝ) (p : ∀ i, α i → ℝ) (l : Fin m) (x : ∀ i, α i) (c : Bool)
    (j : Fin m) (b : α j) : ℝ :=
  if j = l then (if c then (if x j = b then 1 else 0) else p j b)
  else siteKer t (p j) (x j) b

theorem markKer_self_true (t : ℝ) (pn : ∀ i, α i → ℝ) (l : Fin m) (x : ∀ i, α i)
    (b : α l) : markKer t pn l x true l b = if x l = b then 1 else 0 := by
  unfold markKer; rw [if_pos rfl, if_pos rfl]

theorem markKer_self_false (t : ℝ) (pn : ∀ i, α i → ℝ) (l : Fin m) (x : ∀ i, α i)
    (b : α l) : markKer t pn l x false l b = pn l b := by
  unfold markKer; rw [if_pos rfl, if_neg (show ¬ (false = true) by decide)]

theorem markKer_ne (t : ℝ) (pn : ∀ i, α i → ℝ) (l : Fin m) (x : ∀ i, α i) (c : Bool)
    {j : Fin m} (hj : j ≠ l) (b : α j) :
    markKer t pn l x c j b = siteKer t (pn j) (x j) b := by
  unfold markKer; rw [if_neg hj]

/-- Averaging out the marker recovers the plain site retention kernel. -/
theorem mark_mix (t : ℝ) (pn : ∀ i, α i → ℝ) (l : Fin m) (x y : ∀ i, α i) :
    ∑ c : Bool, bern t c * ∏ j, markKer t pn l x c j (y j)
      = ∏ j, siteKer t (pn j) (x j) (y j) := by
  have hsplit : ∀ c : Bool, ∏ j, markKer t pn l x c j (y j)
      = markKer t pn l x c l (y l) * ∏ j ∈ Finset.univ.erase l, siteKer t (pn j) (x j) (y j) := by
    intro c
    have h0 : ∏ j, markKer t pn l x c j (y j)
        = markKer t pn l x c l (y l) * ∏ j ∈ Finset.univ.erase l, markKer t pn l x c j (y j) :=
      (Finset.mul_prod_erase Finset.univ (fun j => markKer t pn l x c j (y j))
        (Finset.mem_univ l)).symm
    rw [h0, Finset.prod_congr rfl (fun j (hj : j ∈ Finset.univ.erase l) =>
      markKer_ne t pn l x c (Finset.ne_of_mem_erase hj) (y j))]
  have hs : ∏ j, siteKer t (pn j) (x j) (y j)
      = siteKer t (pn l) (x l) (y l) * ∏ j ∈ Finset.univ.erase l, siteKer t (pn j) (x j) (y j) :=
    (Finset.mul_prod_erase Finset.univ (fun j => siteKer t (pn j) (x j) (y j))
      (Finset.mem_univ l)).symm
  rw [Fintype.sum_bool, hsplit true, hsplit false, hs, bern_true, bern_false,
    markKer_self_true, markKer_self_false]
  unfold siteKer
  ring

/-! Local copies of the MQNoise retention operators (identical definitions). -/

/-- Site-level retention operator. -/
def retain (t : ℝ) (p : ∀ i, α i → ℝ) (F : (∀ i, α i) → ℝ) (x : ∀ i, α i) : ℝ :=
  ∑ y : (∀ i, α i), (∏ i, siteKer t (p i) (x i) (y i)) * F y

/-- Expectation under the product law. -/
def expect (p : ∀ i, α i → ℝ) (F : (∀ i, α i) → ℝ) : ℝ :=
  ∑ y : (∀ i, α i), (∏ i, p i (y i)) * F y

variable {ν : Type*} [Fintype ν]

/-- Group retention: copy size w.p. `t` and apply site noise, else resample all. -/
def groupRetain (t : ℝ) (q : ν → ℝ) (p : ν → ∀ i, α i → ℝ)
    (F : ν × (∀ i, α i) → ℝ) (z : ν × (∀ i, α i)) : ℝ :=
  t * retain t (p z.1) (fun y => F (z.1, y)) z.2
    + (1 - t) * ∑ n, q n * expect (p n) (fun y => F (n, y))

/-- Joint conditional expectation of `Φ(B_i, B_{i,l}, T)` given `S = z`. -/
def jointExpect (t : ℝ) (q : ν → ℝ) (p : ν → ∀ i, α i → ℝ) (l : Fin m)
    (Φ : Bool → Bool → ν × (∀ i, α i) → ℝ) (z : ν × (∀ i, α i)) : ℝ :=
  t * ∑ c : Bool, bern t c * ∑ y : (∀ i, α i),
        (∏ j, markKer t (p z.1) l z.2 c j (y j)) * Φ true c (z.1, y)
  + (1 - t) * ∑ n, q n * ∑ c : Bool, bern t c * ∑ y : (∀ i, α i),
        (∏ j, p n j (y j)) * Φ false c (n, y)

/-- Input masked by multiplication. -/
def maskIn (inMask W : ν × (∀ i, α i) → ℝ) : ν × (∀ i, α i) → ℝ :=
  fun T => inMask T * W T

/-- The marked observable `B_i B_{i,l} G(T)`. -/
def markObs (G : ν × (∀ i, α i) → ℝ) : Bool → Bool → ν × (∀ i, α i) → ℝ :=
  fun b c T => ind b * ind c * G T

/-- The masked coupling `R_t` at the output site `l`. -/
noncomputable def Rt (t : ℝ) (q : ν → ℝ) (p : ν → ∀ i, α i → ℝ) (l : Fin m)
    (inMask outMask W : ν × (∀ i, α i) → ℝ) (z : ν × (∀ i, α i)) : ℝ :=
  outMask z * ((t ^ 2)⁻¹ * jointExpect t q p l (markObs (maskIn inMask W)) z)

/-- Expectation with the size and site `l` copied, other sites retained w.p. `t`. -/
def copyExpect (t : ℝ) (p : ν → ∀ i, α i → ℝ) (l : Fin m) (F : ν × (∀ i, α i) → ℝ)
    (z : ν × (∀ i, α i)) : ℝ :=
  ∑ y : (∀ i, α i), (∏ j, markKer t (p z.1) l z.2 true j (y j)) * F (z.1, y)

/-- The masked operator `R_0`. -/
def R0 (p : ν → ∀ i, α i → ℝ) (l : Fin m) (inMask outMask W : ν × (∀ i, α i) → ℝ)
    (z : ν × (∀ i, α i)) : ℝ :=
  outMask z * copyExpect 0 p l (maskIn inMask W) z

/-- Consistency: the joint law has the MQNoise group-retention kernel as its `T`-marginal. -/
theorem jointExpect_marginal (t : ℝ) (q : ν → ℝ) (p : ν → ∀ i, α i → ℝ) (l : Fin m)
    (F : ν × (∀ i, α i) → ℝ) (z : ν × (∀ i, α i)) :
    jointExpect t q p l (fun _ _ T => F T) z = groupRetain t q p F z := by
  have h1 : ∀ (n : ν) (x : ∀ i, α i), ∑ c : Bool, bern t c * ∑ y : (∀ i, α i),
        (∏ j, markKer t (p n) l x c j (y j)) * F (n, y)
      = ∑ y : (∀ i, α i), (∏ j, siteKer t (p n j) (x j) (y j)) * F (n, y) := by
    intro n x
    rw [Fintype.sum_bool, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    rw [← mark_mix t (p n) l x y, Fintype.sum_bool]
    ring
  have h2 : ∀ n : ν, ∑ c : Bool, bern t c * ∑ y : (∀ i, α i), (∏ j, p n j (y j)) * F (n, y)
      = ∑ y : (∀ i, α i), (∏ j, p n j (y j)) * F (n, y) := by
    intro n
    rw [Fintype.sum_bool, bern_true, bern_false]
    ring
  simp only [jointExpect, groupRetain, retain, expect]
  rw [h1]
  simp only [h2]

/-- Marked identity: the observable `B_i B_{i,l} G(T)` has conditional mean `t·t·copyExpect`. -/
theorem jointExpect_marked (t : ℝ) (q : ν → ℝ) (p : ν → ∀ i, α i → ℝ) (l : Fin m)
    (G : ν × (∀ i, α i) → ℝ) (z : ν × (∀ i, α i)) :
    jointExpect t q p l (markObs G) z = t * t * copyExpect t p l G z := by
  simp only [jointExpect, copyExpect, markObs]
  rw [Fintype.sum_bool, bern_true, bern_false, ind_true, ind_false]
  simp only [one_mul, mul_one, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  ring

/-- Main theorem: `t^{-2}` cancels both retention probabilities. -/
theorem Rt_eq (t : ℝ) (q : ν → ℝ) (p : ν → ∀ i, α i → ℝ) (l : Fin m)
    (inMask outMask W : ν × (∀ i, α i) → ℝ) (ht : t ≠ 0) (z : ν × (∀ i, α i)) :
    Rt t q p l inMask outMask W z = outMask z * copyExpect t p l (maskIn inMask W) z := by
  unfold Rt
  rw [jointExpect_marked]
  have h2 : (t ^ 2)⁻¹ * (t * t) = 1 := by
    rw [← pow_two]; exact inv_mul_cancel₀ (pow_ne_zero 2 ht)
  rw [← mul_assoc ((t ^ 2)⁻¹), h2, one_mul]

/-- `R_t` depends on the input only through the masked input. -/
theorem Rt_congr (t : ℝ) (q : ν → ℝ) (p : ν → ∀ i, α i → ℝ) (l : Fin m)
    (inMask inMask' outMask W W' : ν × (∀ i, α i) → ℝ)
    (h : ∀ T, inMask T * W T = inMask' T * W' T) (z : ν × (∀ i, α i)) :
    Rt t q p l inMask outMask W z = Rt t q p l inMask' outMask W' z := by
  have hf : maskIn inMask W = maskIn inMask' W' := funext h
  unfold Rt
  rw [hf]

/-- An idempotent input mask applied twice cancels. -/
theorem Rt_inMask_idem (t : ℝ) (q : ν → ℝ) (p : ν → ∀ i, α i → ℝ) (l : Fin m)
    (inMask outMask W : ν × (∀ i, α i) → ℝ)
    (hid : ∀ T, inMask T * inMask T = inMask T) (z : ν × (∀ i, α i)) :
    Rt t q p l inMask outMask (maskIn inMask W) z = Rt t q p l inMask outMask W z :=
  Rt_congr t q p l inMask inMask outMask (maskIn inMask W) W
    (fun T => by
      show inMask T * (inMask T * W T) = inMask T * W T
      rw [← mul_assoc, hid]) z

/-- An idempotent output mask applied twice cancels. -/
theorem Rt_outMask_idem (t : ℝ) (q : ν → ℝ) (p : ν → ∀ i, α i → ℝ) (l : Fin m)
    (inMask outMask W : ν × (∀ i, α i) → ℝ)
    (hid : ∀ z, outMask z * outMask z = outMask z) (z : ν × (∀ i, α i)) :
    outMask z * Rt t q p l inMask outMask W z = Rt t q p l inMask outMask W z := by
  unfold Rt
  rw [← mul_assoc, hid]

/-- Inactive output sites give zero. -/
theorem Rt_inactive (t : ℝ) (q : ν → ℝ) (p : ν → ∀ i, α i → ℝ) (l : Fin m)
    (inMask outMask W : ν × (∀ i, α i) → ℝ) (z : ν × (∀ i, α i)) (h0 : outMask z = 0) :
    Rt t q p l inMask outMask W z = 0 := by
  unfold Rt
  rw [h0, zero_mul]

/-- `R_0` depends on the output list only through the size and the draw at site `l`. -/
theorem copyExpect_zero_local (p : ν → ∀ i, α i → ℝ) (l : Fin m)
    (F : ν × (∀ i, α i) → ℝ) (n : ν) (x x' : ∀ i, α i) (h : x l = x' l) :
    copyExpect 0 p l F (n, x) = copyExpect 0 p l F (n, x') := by
  simp only [copyExpect]
  apply Finset.sum_congr rfl
  intro y _
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j = l
  · rw [← hj] at h
    rw [← hj, markKer_self_true, markKer_self_true, h]
  · rw [markKer_ne 0 (p n) l x true hj, markKer_ne 0 (p n) l x' true hj,
      siteKer_zero, siteKer_zero]

/-- Pointwise factorization: product law times the event `X_l = x_l`. -/
theorem prod_law_mark (pn : ∀ i, α i → ℝ) (l : Fin m) (x y : ∀ i, α i) :
    (∏ j, pn j (y j)) * (if y l = x l then (1:ℝ) else 0)
      = pn l (x l) * ∏ j, markKer 0 pn l x true j (y j) := by
  have hL : ∏ j, pn j (y j) = pn l (y l) * ∏ j ∈ Finset.univ.erase l, pn j (y j) :=
    (Finset.mul_prod_erase Finset.univ (fun j => pn j (y j)) (Finset.mem_univ l)).symm
  have hR : ∏ j, markKer 0 pn l x true j (y j)
      = markKer 0 pn l x true l (y l) * ∏ j ∈ Finset.univ.erase l, markKer 0 pn l x true j (y j) :=
    (Finset.mul_prod_erase Finset.univ (fun j => markKer 0 pn l x true j (y j))
      (Finset.mem_univ l)).symm
  have hE : ∏ j ∈ Finset.univ.erase l, markKer 0 pn l x true j (y j)
      = ∏ j ∈ Finset.univ.erase l, pn j (y j) :=
    Finset.prod_congr rfl (fun j (hj : j ∈ Finset.univ.erase l) => by
      show markKer 0 pn l x true j (y j) = pn j (y j)
      rw [markKer_ne 0 pn l x true (Finset.ne_of_mem_erase hj), siteKer_zero])
  rw [hL, hR, hE, markKer_self_true]
  by_cases h : y l = x l
  · rw [if_pos h, if_pos h.symm, h]; ring
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]; ring

/-- Tower identity: `E[F · 1{X_l = x_l} | N = n] = p_{n,l}(x_l) · R_0 F(n, x)`. -/
theorem copyExpect_zero_tower (p : ν → ∀ i, α i → ℝ) (l : Fin m)
    (F : ν × (∀ i, α i) → ℝ) (n : ν) (x : ∀ i, α i) :
    ∑ y : (∀ i, α i), (∏ j, p n j (y j)) * (if y l = x l then (1:ℝ) else 0) * F (n, y)
      = p n l (x l) * copyExpect 0 p l F (n, x) := by
  simp only [copyExpect]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [prod_law_mark (p n) l x y]
  ring

/-- Normalization of the `t = 0` copy kernel. -/
theorem copyExpect_zero_one (p : ν → ∀ i, α i → ℝ) (l : Fin m)
    (hp : ∀ n i, ∑ b, p n i b = 1) (n : ν) (x : ∀ i, α i) :
    copyExpect 0 p l (fun _ => 1) (n, x) = 1 := by
  have h : ∑ y : (∀ i, α i), ∏ j, markKer 0 (p n) l x true j (y j)
      = ∏ j, ∑ b, markKer 0 (p n) l x true j b :=
    (Fintype.prod_sum (fun j (b : α j) => markKer 0 (p n) l x true j b)).symm
  have hc : copyExpect 0 p l (fun _ => 1) (n, x)
      = ∑ y : (∀ i, α i), ∏ j, markKer 0 (p n) l x true j (y j) := by
    unfold copyExpect
    exact Finset.sum_congr rfl (fun y _ => mul_one _)
  rw [hc, h]
  apply Finset.prod_eq_one
  intro j _
  by_cases hj : j = l
  · rw [← hj]
    rw [Finset.sum_congr rfl (fun b _ => markKer_self_true 0 (p n) j x b),
      Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  · rw [Finset.sum_congr rfl (fun b _ => markKer_ne 0 (p n) l x true hj b)]
    rw [Finset.sum_congr rfl (fun b _ => siteKer_zero (p n j) (x j) b)]
    exact hp n j

/-- `R_0 F` is the conditional expectation given `(N, X_l)` (ratio form). -/
theorem copyExpect_zero_condExp (p : ν → ∀ i, α i → ℝ) (l : Fin m)
    (hp : ∀ n i, ∑ b, p n i b = 1) (F : ν × (∀ i, α i) → ℝ) (n : ν) (x : ∀ i, α i)
    (hpos : p n l (x l) ≠ 0) :
    copyExpect 0 p l F (n, x) =
      (∑ y : (∀ i, α i), (∏ j, p n j (y j)) * (if y l = x l then (1:ℝ) else 0) * F (n, y)) /
      (∑ y : (∀ i, α i), (∏ j, p n j (y j)) * (if y l = x l then (1:ℝ) else 0)) := by
  have hden : ∑ y : (∀ i, α i), (∏ j, p n j (y j)) * (if y l = x l then (1:ℝ) else 0)
      = p n l (x l) := by
    have h := copyExpect_zero_tower p l (fun _ => (1:ℝ)) n x
    rw [copyExpect_zero_one p l hp n x] at h
    simp only [mul_one] at h
    exact h
  rw [hden, copyExpect_zero_tower p l F n x, eq_div_iff hpos]
  ring

/-- Masked `R_0`: output mask times the conditional expectation of the masked input. -/
theorem R0_masked_condExp (p : ν → ∀ i, α i → ℝ) (l : Fin m)
    (hp : ∀ n i, ∑ b, p n i b = 1) (inMask outMask W : ν × (∀ i, α i) → ℝ)
    (n : ν) (x : ∀ i, α i) (hpos : p n l (x l) ≠ 0) :
    R0 p l inMask outMask W (n, x) = outMask (n, x) *
      ((∑ y : (∀ i, α i), (∏ j, p n j (y j)) * (if y l = x l then (1:ℝ) else 0)
          * maskIn inMask W (n, y)) /
       (∑ y : (∀ i, α i), (∏ j, p n j (y j)) * (if y l = x l then (1:ℝ) else 0))) := by
  unfold R0
  exact congrArg (fun v => outMask (n, x) * v)
    (copyExpect_zero_condExp p l hp (maskIn inMask W) n x hpos)

end MQSite

#print axioms MQSite.mark_mix
#print axioms MQSite.jointExpect_marginal
#print axioms MQSite.jointExpect_marked
#print axioms MQSite.Rt_eq
#print axioms MQSite.Rt_congr
#print axioms MQSite.Rt_inMask_idem
#print axioms MQSite.Rt_outMask_idem
#print axioms MQSite.Rt_inactive
#print axioms MQSite.copyExpect_zero_local
#print axioms MQSite.prod_law_mark
#print axioms MQSite.copyExpect_zero_tower
#print axioms MQSite.copyExpect_zero_one
#print axioms MQSite.copyExpect_zero_condExp
#print axioms MQSite.R0_masked_condExp
