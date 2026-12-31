/-
  Module MQSeries: series reduction on an arbitrary finite path.

  Manuscript statements addressed (from "Zero-mass subdivisions" and "Noncollapse"):

  (a) Take a path with vertices 0,1,...,n and edge i joining i and i+1, with
      conductance c_i > 0 (resistance 1/c_i). Let u be harmonic at every interior
      vertex. Interior vertices have zero mass, so the limit equation reads
        c_{k-1}(u_k - u_{k-1}) + c_k(u_k - u_{k+1}) = 0.
      Then the current I_i = c_i (u_i - u_{i+1}) is the same on every edge.
      The endpoint difference is u_0 - u_n = I * R with R = sum_i 1/c_i.
      Equivalently, the net current equals (1/R) times the endpoint difference.
      The energy satisfies
        sum_i c_i (u_i - u_{i+1})^2 = I^2 R = (u_0 - u_n)^2 / R.

  (b) Endpoint crossing. Put mass 1 at both endpoints and mass 0 inside, and use
      terminal function f = indicator of the last vertex. The equation
      (M+L)u = Mf at the endpoints reads
        u_0 + c_0(u_0 - u_1) = 0,
        u_n + c_{n-1}(u_n - u_{n-1}) = 1.
      Then u_0 = 1/(R+2) and u_n = (R+1)/(R+2).
      When the resistances sum to R = 1, the crossing probability is u_0 = 1/3.
      This is the solution of 2u_0 - u_1 = 0, 2u_1 - u_0 = 1, which is also
      proved directly.

  (c) Subdivision energy. Take resistances r_i/(cS) with S = sum r_i and r_i > 0.
      The conductances are cS/r_i. Then
        sum_i (cS/r_i) * r_i^2 = c S^2   (with d^p = r_i^2),
      and the resistances sum to 1/c. Also, t^p (1/3) <= 2 W^p S^2 implies
      t^p <= 6 W^p S^2.

  What is formalized: (a), (b) and (c), exactly as stated, as algebraic facts
  about the zero-mass limit equations.

  What remains (missing bridges, not formalized):
  * the epsilon -> 0 convergence of resolvent solutions, using positive
    definiteness of M+L at epsilon = 0;
  * the probabilistic identification u_i = E_i f(Y_T), and the Poisson-tick
    derivation of inequality (1);
  * the limit t -> d(x,y);
  * the infimum over label paths and the Markov-type consequences.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace MQSeries

open Finset

noncomputable section

/-- Current through edge i (from vertex i to vertex i+1). -/
def current (c u : ℕ → ℝ) (i : ℕ) : ℝ := c i * (u i - u (i + 1))

/-- Total series resistance of the edges 0,...,n-1. -/
def resistance (n : ℕ) (c : ℕ → ℝ) : ℝ := ∑ i ∈ range n, 1 / c i

/-- Zero-mass Kirchhoff (harmonic) equation at every interior vertex k+1, k+1 < n. -/
def HarmonicInterior (n : ℕ) (c u : ℕ → ℝ) : Prop :=
  ∀ k, k + 1 < n → c k * (u (k + 1) - u k) + c (k + 1) * (u (k + 1) - u (k + 2)) = 0

theorem current_succ (n : ℕ) (c u : ℕ → ℝ) (h : HarmonicInterior n c u)
    (k : ℕ) (hk : k + 1 < n) : current c u (k + 1) = current c u k := by
  have hh := h k hk
  rw [show c k * (u (k + 1) - u k) = -(c k * (u k - u (k + 1))) by ring] at hh
  unfold current
  linarith

/-- Constant current derived from harmonicity. -/
theorem current_const (n : ℕ) (c u : ℕ → ℝ) (h : HarmonicInterior n c u) :
    ∀ i, i < n → current c u i = current c u 0 := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [current_succ n c u h k hk]
    exact ih (by omega)

theorem drop_eq (n : ℕ) (c u : ℕ → ℝ) (hc : ∀ i, i < n → 0 < c i)
    (h : HarmonicInterior n c u) (i : ℕ) (hi : i < n) :
    u i - u (i + 1) = current c u 0 / c i := by
  have hne : c i ≠ 0 := (hc i hi).ne'
  rw [← current_const n c u h i hi, eq_div_iff hne]
  unfold current
  ring

theorem telescope (u : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, (u i - u (i + 1)) = u 0 - u n := by
  induction n with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; ring

theorem resistance_pos (n : ℕ) (c : ℕ → ℝ) (hn : 0 < n)
    (hc : ∀ i, i < n → 0 < c i) : 0 < resistance n c :=
  sum_pos (fun i hi => one_div_pos.mpr (hc i (mem_range.mp hi))) ⟨0, mem_range.mpr hn⟩

/-- Endpoint difference equals current times total series resistance. -/
theorem endpoint_drop (n : ℕ) (c u : ℕ → ℝ) (hc : ∀ i, i < n → 0 < c i)
    (h : HarmonicInterior n c u) :
    u 0 - u n = current c u 0 * resistance n c := by
  rw [← telescope u n]
  unfold resistance
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  rw [drop_eq n c u hc h i (mem_range.mp hi)]
  ring

/-- Net current = effective conductance (1/R) times endpoint difference. -/
theorem current_eq_drop_div (n : ℕ) (c u : ℕ → ℝ) (hn : 0 < n)
    (hc : ∀ i, i < n → 0 < c i) (h : HarmonicInterior n c u) :
    current c u 0 = (u 0 - u n) / resistance n c := by
  rw [eq_div_iff (resistance_pos n c hn hc).ne', endpoint_drop n c u hc h]

/-- Energy identity: dissipated energy equals I^2 R. -/
theorem energy_eq_current_sq (n : ℕ) (c u : ℕ → ℝ) (hc : ∀ i, i < n → 0 < c i)
    (h : HarmonicInterior n c u) :
    ∑ i ∈ range n, c i * (u i - u (i + 1)) ^ 2
      = current c u 0 ^ 2 * resistance n c := by
  unfold resistance
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  have hi' := mem_range.mp hi
  have hne : c i ≠ 0 := (hc i hi').ne'
  rw [drop_eq n c u hc h i hi', div_eq_mul_inv, one_div]
  have hinv : c i * (c i)⁻¹ = 1 := mul_inv_cancel₀ hne
  calc c i * (current c u 0 * (c i)⁻¹) ^ 2
      = (c i * (c i)⁻¹) * (current c u 0 ^ 2 * (c i)⁻¹) := by ring
    _ = current c u 0 ^ 2 * (c i)⁻¹ := by rw [hinv]; ring

/-- Energy identity in terms of the endpoint difference: (u_0 - u_n)^2 / R. -/
theorem energy_eq_drop_sq (n : ℕ) (c u : ℕ → ℝ) (hn : 0 < n)
    (hc : ∀ i, i < n → 0 < c i) (h : HarmonicInterior n c u) :
    ∑ i ∈ range n, c i * (u i - u (i + 1)) ^ 2
      = (u 0 - u n) ^ 2 / resistance n c := by
  rw [energy_eq_current_sq n c u hc h, endpoint_drop n c u hc h,
    eq_div_iff (resistance_pos n c hn hc).ne']
  ring

/-- Endpoint crossing on a series path with unit endpoint masses. -/
theorem crossing_general (m : ℕ) (c u : ℕ → ℝ) (hc : ∀ i, i < m + 1 → 0 < c i)
    (h : HarmonicInterior (m + 1) c u)
    (h0 : u 0 + c 0 * (u 0 - u 1) = 0)
    (hn : u (m + 1) + c m * (u (m + 1) - u m) = 1) :
    u 0 = 1 / (resistance (m + 1) c + 2) ∧
      u (m + 1) = (resistance (m + 1) c + 1) / (resistance (m + 1) c + 2) := by
  have hR := resistance_pos (m + 1) c (by omega) hc
  have hd := endpoint_drop (m + 1) c u hc h
  have e0 : current c u 0 = c 0 * (u 0 - u 1) := by simp [current]
  have em : current c u m = current c u 0 := current_const (m + 1) c u h m (by omega)
  have em' : c m * (u (m + 1) - u m) = -current c u m := by unfold current; ring
  have hu0 : u 0 = -current c u 0 := by linarith
  have hun : u (m + 1) = 1 + current c u 0 := by
    rw [em', em] at hn; linarith
  have key : current c u 0 * resistance (m + 1) c = -2 * current c u 0 - 1 := by
    rw [hu0, hun] at hd; linarith
  have hpos : 0 < resistance (m + 1) c + 2 := by linarith
  constructor
  · rw [eq_div_iff hpos.ne', hu0]
    calc -current c u 0 * (resistance (m + 1) c + 2)
        = -(current c u 0 * resistance (m + 1) c) - 2 * current c u 0 := by ring
      _ = 1 := by rw [key]; ring
  · rw [eq_div_iff hpos.ne', hun]
    calc (1 + current c u 0) * (resistance (m + 1) c + 2)
        = resistance (m + 1) c + 2 + current c u 0 * resistance (m + 1) c
            + 2 * current c u 0 := by ring
      _ = resistance (m + 1) c + 1 := by rw [key]; ring

/-- Main new result: crossing probability exactly 1/3 when the total resistance is 1. -/
theorem crossing_one_third (m : ℕ) (c u : ℕ → ℝ) (hc : ∀ i, i < m + 1 → 0 < c i)
    (h : HarmonicInterior (m + 1) c u)
    (h0 : u 0 + c 0 * (u 0 - u 1) = 0)
    (hn : u (m + 1) + c m * (u (m + 1) - u m) = 1)
    (hR1 : resistance (m + 1) c = 1) :
    u 0 = 1 / 3 ∧ u (m + 1) = 2 / 3 := by
  obtain ⟨a, b⟩ := crossing_general m c u hc h h0 hn
  rw [hR1] at a b
  constructor
  · rw [a]; norm_num
  · rw [b]; norm_num

/-- The reduced two-vertex system 2u0 - u1 = 0, 2u1 - u0 = 1. -/
theorem two_vertex_system (u0 u1 : ℝ) (h1 : 2 * u0 - u1 = 0) (h2 : 2 * u1 - u0 = 1) :
    u0 = 1 / 3 ∧ u1 = 2 / 3 := by
  constructor <;> linarith

/-- Subdivision energy: conductances cS/r_i against d^p = r_i^2 give c S^2. -/
theorem subdivision_energy (n : ℕ) (r : ℕ → ℝ) (C : ℝ) (hr : ∀ i, i < n → 0 < r i) :
    ∑ i ∈ range n, (C * (∑ j ∈ range n, r j) / r i) * r i ^ 2
      = C * (∑ j ∈ range n, r j) ^ 2 := by
  have hterm : ∀ i ∈ range n, (C * (∑ j ∈ range n, r j) / r i) * r i ^ 2
      = C * (∑ j ∈ range n, r j) * r i := by
    intro i hi
    have hne : r i ≠ 0 := (hr i (mem_range.mp hi)).ne'
    have hinv : r i * (r i)⁻¹ = 1 := mul_inv_cancel₀ hne
    rw [div_eq_mul_inv]
    calc C * (∑ j ∈ range n, r j) * (r i)⁻¹ * r i ^ 2
        = C * (∑ j ∈ range n, r j) * (r i * (r i)⁻¹) * r i := by ring
      _ = C * (∑ j ∈ range n, r j) * r i := by rw [hinv]; ring
  rw [sum_congr rfl hterm, ← mul_sum]
  ring

/-- The subdivision resistances r_i/(cS) sum to 1/c. -/
theorem subdivision_resistance (n : ℕ) (r : ℕ → ℝ) (C : ℝ) (hC : 0 < C)
    (hS : 0 < ∑ j ∈ range n, r j) :
    ∑ i ∈ range n, r i / (C * ∑ j ∈ range n, r j) = 1 / C := by
  have hCS : C * (∑ j ∈ range n, r j) ≠ 0 := (mul_pos hC hS).ne'
  have hinv : (C * ∑ j ∈ range n, r j) * (C * ∑ j ∈ range n, r j)⁻¹ = 1 :=
    mul_inv_cancel₀ hCS
  have hsum : ∑ i ∈ range n, r i / (C * ∑ j ∈ range n, r j)
      = (∑ i ∈ range n, r i) * (C * ∑ j ∈ range n, r j)⁻¹ := by
    rw [sum_mul]
    refine sum_congr rfl ?_
    intro i _
    rw [div_eq_mul_inv]
  rw [hsum, eq_div_iff hC.ne']
  calc (∑ i ∈ range n, r i) * (C * ∑ j ∈ range n, r j)⁻¹ * C
      = (C * ∑ j ∈ range n, r j) * (C * ∑ j ∈ range n, r j)⁻¹ := by ring
    _ = 1 := hinv

/-- Noncollapse arithmetic: retaining the 1/3 crossing event yields the factor 6. -/
theorem noncollapse_bound (A B : ℝ) (h : A * (1 / 3) ≤ 2 * B) : A ≤ 6 * B := by
  linarith

end

end MQSeries

#print axioms MQSeries.current_const
#print axioms MQSeries.endpoint_drop
#print axioms MQSeries.current_eq_drop_div
#print axioms MQSeries.energy_eq_current_sq
#print axioms MQSeries.energy_eq_drop_sq
#print axioms MQSeries.crossing_general
#print axioms MQSeries.crossing_one_third
#print axioms MQSeries.two_vertex_system
#print axioms MQSeries.subdivision_energy
#print axioms MQSeries.subdivision_resistance
#print axioms MQSeries.noncollapse_bound
