/-
  Module MQPath: the chain (path) infimum over actual finite label paths,
  its metric properties, and noncollapse with explicit constants derived from
  the endpoint energy test.

  Manuscript statement (Theorem; "Noncollapse" paragraph):
    Let p > 2, a = p/2, and W = W_p(X,d) < ∞. Then the path infimum
      ρ(x,y) = inf_{x = x_0, ..., x_k = y} Σ_{i=1}^k d(x_{i-1},x_i)^a
    is a metric with ρ ≤ d^a ≤ √6 W^a ρ.
    The noncollapse argument puts unit masses on the two endpoints of a label
    path with no consecutive repetitions, uses resistances r_i/S with
    r_i = d(x_{i-1},x_i)^a and S = Σ r_i, and reads off three facts:
    the crossing probability is 1/3, the energy is S^2, and (1) holds.
    Letting ε ↓ 0 and then t ↑ d(x,y) gives d(x,y)^p ≤ 6 W^p S^2.

  What is formalized here (for an arbitrary metric space X and real p > 0):
  * `pathCost`, `pathEnd`: the cost Σ f(x_{i-1},x_i) and the endpoint of an
    actual finite path, given as a start point and a list of further points.
  * `rho f x y = sInf {pathCost f x l | pathEnd x l = y}`: the chain infimum.
  * For any nonnegative f: ρ ≥ 0, ρ(x,x) = 0, ρ ≤ f (single edge path), and
    the triangle inequality via concatenation. Symmetry holds for symmetric f,
    via explicit path reversal.
  * `EndpointEnergyTest X p W` records inequality (1) in its zero-mass limit,
    retaining only the crossing event. Take a labelled series path
    0, ..., m+1 with conductances c_i > 0, unit endpoint masses and zero
    interior masses. Let u solve the limiting equations (M+L)u = M·1_{last}.
    Then for every 0 ≤ t < d(v_0,v_{m+1}),
      t^p · u_0 ≤ 2 W^p Σ_i c_i d(v_i,v_{i+1})^p.
    This test does NOT contain the conclusion. It is about a single explicit
    network, whereas the conclusion concerns infima over all paths.
  * From the test we derive, with explicit constants, for any path:
      d(x,y)^p ≤ 6 W^p (pathCost (d^{p/2}) x l)^2   (`noncollapse_path`).
    This proof constructs the potential explicitly and checks the Kirchhoff
    equations. It computes the crossing value u_0 = 1/3 and the energy S^2
    exactly. It removes consecutive repetitions from the path with
    `compress`. It performs the limit t ↑ d(x,y) by an elementary
    exp/log estimate (`rpow_le_of_forall_lt`).
  * Consequences: d^p ≤ 6 W^p ρ^2, ρ(x,y) > 0 for x ≠ y, and
    d^{p/2} ≤ √6 · W^{p/2} · ρ. Together these give the full bi-Lipschitz
    metric package `rho_metric_bounds`.

  What remains (missing bridges, not formalized):
  * the derivation of the endpoint energy test from the weak Markov type
    inequality: Poisson ticks, conditioning on tick counts, and the
    identification u_i = E_i f(Y_T);
  * the ε → 0 resolvent convergence for zero-mass subdivisions;
  * the energy transfer to arbitrary chains, the bound W_2(X,ρ) ≤ C W^a
    (via manuscript Q), and the moment inequality (via manuscript R).
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace MQPath

open Finset

noncomputable section

section Paths

variable {X : Type*}

/-- Cost of the path starting at `x` and visiting the points of `l` in order. -/
def pathCost (f : X → X → ℝ) : X → List X → ℝ
  | _, [] => 0
  | x, y :: l => f x y + pathCost f y l

/-- Endpoint of the path starting at `x` and visiting the points of `l`. -/
def pathEnd : X → List X → X
  | x, [] => x
  | _, y :: l => pathEnd y l

@[simp] theorem pathCost_nil (f : X → X → ℝ) (x : X) : pathCost f x [] = 0 := rfl

@[simp] theorem pathCost_cons (f : X → X → ℝ) (x y : X) (l : List X) :
    pathCost f x (y :: l) = f x y + pathCost f y l := rfl

theorem pathEnd_append (x : X) (l₁ l₂ : List X) :
    pathEnd x (l₁ ++ l₂) = pathEnd (pathEnd x l₁) l₂ := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons y l ih =>
    show pathEnd y (l ++ l₂) = pathEnd (pathEnd y l) l₂
    exact ih y

theorem pathCost_append (f : X → X → ℝ) (x : X) (l₁ l₂ : List X) :
    pathCost f x (l₁ ++ l₂) = pathCost f x l₁ + pathCost f (pathEnd x l₁) l₂ := by
  induction l₁ generalizing x with
  | nil =>
    show pathCost f x l₂ = 0 + pathCost f x l₂
    ring
  | cons y l ih =>
    show f x y + pathCost f y (l ++ l₂) = (f x y + pathCost f y l) + pathCost f (pathEnd y l) l₂
    rw [ih y]; ring

theorem pathCost_nonneg (f : X → X → ℝ) (hf : ∀ x y, 0 ≤ f x y) (x : X) (l : List X) :
    0 ≤ pathCost f x l := by
  induction l generalizing x with
  | nil => show (0:ℝ) ≤ 0; exact le_rfl
  | cons y l ih =>
    show 0 ≤ f x y + pathCost f y l
    exact add_nonneg (hf x y) (ih y)

/-- Reversed path: from `pathEnd x l` back to `x`. -/
def revPath : X → List X → List X
  | _, [] => []
  | x, y :: l => revPath y l ++ [x]

theorem pathEnd_revPath (x : X) (l : List X) : pathEnd (pathEnd x l) (revPath x l) = x := by
  cases l with
  | nil => rfl
  | cons y l =>
    show pathEnd (pathEnd y l) (revPath y l ++ [x]) = x
    rw [pathEnd_append]; rfl

theorem pathCost_revPath (f : X → X → ℝ) (hs : ∀ x y, f x y = f y x) (x : X) (l : List X) :
    pathCost f (pathEnd x l) (revPath x l) = pathCost f x l := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih =>
    show pathCost f (pathEnd y l) (revPath y l ++ [x]) = f x y + pathCost f y l
    rw [pathCost_append, ih y, pathEnd_revPath]
    show pathCost f y l + (f y x + 0) = f x y + pathCost f y l
    rw [hs y x]; ring

/-- The set of costs of actual finite paths from `x` to `y`. -/
def costSet (f : X → X → ℝ) (x y : X) : Set ℝ :=
  {s | ∃ l : List X, pathEnd x l = y ∧ pathCost f x l = s}

/-- The chain infimum over actual finite paths. -/
def rho (f : X → X → ℝ) (x y : X) : ℝ := sInf (costSet f x y)

theorem mem_costSet (f : X → X → ℝ) (x y : X) (l : List X) (h : pathEnd x l = y) :
    pathCost f x l ∈ costSet f x y := by
  simp only [costSet, Set.mem_setOf_eq]
  exact ⟨l, h, rfl⟩

theorem costSet_nonempty (f : X → X → ℝ) (x y : X) : (costSet f x y).Nonempty :=
  ⟨pathCost f x [y], mem_costSet f x y [y] rfl⟩

theorem costSet_bdd (f : X → X → ℝ) (hf : ∀ x y, 0 ≤ f x y) (x y : X) :
    BddBelow (costSet f x y) := by
  refine ⟨0, ?_⟩
  intro s hs
  simp only [costSet, Set.mem_setOf_eq] at hs
  obtain ⟨l, _, rfl⟩ := hs
  exact pathCost_nonneg f hf x l

theorem rho_le_cost (f : X → X → ℝ) (hf : ∀ x y, 0 ≤ f x y) (x y : X) (l : List X)
    (h : pathEnd x l = y) : rho f x y ≤ pathCost f x l :=
  csInf_le (costSet_bdd f hf x y) (mem_costSet f x y l h)

theorem le_rho (f : X → X → ℝ) (x y : X) (b : ℝ)
    (h : ∀ l : List X, pathEnd x l = y → b ≤ pathCost f x l) : b ≤ rho f x y := by
  apply le_csInf (costSet_nonempty f x y)
  intro s hs
  simp only [costSet, Set.mem_setOf_eq] at hs
  obtain ⟨l, hl, rfl⟩ := hs
  exact h l hl

theorem rho_nonneg (f : X → X → ℝ) (hf : ∀ x y, 0 ≤ f x y) (x y : X) : 0 ≤ rho f x y :=
  le_rho f x y 0 (fun l _ => pathCost_nonneg f hf x l)

theorem rho_self (f : X → X → ℝ) (hf : ∀ x y, 0 ≤ f x y) (x : X) : rho f x x = 0 :=
  le_antisymm (rho_le_cost f hf x x [] rfl) (rho_nonneg f hf x x)

/-- Single-edge bound: ρ ≤ f. -/
theorem rho_le_edge (f : X → X → ℝ) (hf : ∀ x y, 0 ≤ f x y) (x y : X) : rho f x y ≤ f x y := by
  have h : rho f x y ≤ f x y + 0 := rho_le_cost f hf x y [y] rfl
  linarith

theorem rho_symm_le (f : X → X → ℝ) (hf : ∀ x y, 0 ≤ f x y) (hs : ∀ x y, f x y = f y x)
    (x y : X) : rho f y x ≤ rho f x y := by
  apply le_rho f x y
  intro l hl
  subst hl
  have h1 := rho_le_cost f hf (pathEnd x l) x (revPath x l) (pathEnd_revPath x l)
  rwa [pathCost_revPath f hs x l] at h1

theorem rho_symm (f : X → X → ℝ) (hf : ∀ x y, 0 ≤ f x y) (hs : ∀ x y, f x y = f y x)
    (x y : X) : rho f x y = rho f y x :=
  le_antisymm (rho_symm_le f hf hs y x) (rho_symm_le f hf hs x y)

/-- Triangle inequality for the chain infimum (via concatenation of paths). -/
theorem rho_triangle (f : X → X → ℝ) (hf : ∀ x y, 0 ≤ f x y) (x y z : X) :
    rho f x z ≤ rho f x y + rho f y z := by
  have h1 : ∀ l₁ : List X, pathEnd x l₁ = y → rho f x z - pathCost f x l₁ ≤ rho f y z := by
    intro l₁ hl₁
    apply le_rho
    intro l₂ hl₂
    have h := rho_le_cost f hf x z (l₁ ++ l₂) (by rw [pathEnd_append, hl₁, hl₂])
    rw [pathCost_append, hl₁] at h
    linarith
  have h2 : rho f x z - rho f y z ≤ rho f x y := by
    apply le_rho
    intro l₁ hl₁
    have h := h1 l₁ hl₁
    linarith
  linarith

/-- Vertex sequence of a path: index 0 is the start. -/
def vtx : X → List X → ℕ → X
  | x, _, 0 => x
  | x, [], _ + 1 => x
  | _, y :: l, n + 1 => vtx y l n

theorem vtx_zero (x : X) (l : List X) : vtx x l 0 = x := by
  cases l <;> rfl

theorem vtx_cons_succ (x y : X) (l : List X) (n : ℕ) : vtx x (y :: l) (n + 1) = vtx y l n := rfl

theorem pathCost_eq_sum (f : X → X → ℝ) (x : X) (l : List X) :
    pathCost f x l = ∑ i ∈ range l.length, f (vtx x l i) (vtx x l (i + 1)) := by
  induction l generalizing x with
  | nil => simp
  | cons y l ih =>
    rw [List.length_cons, sum_range_succ', pathCost_cons, ih y, add_comm (f x y)]
    first
      | rfl
      | simp only [vtx_cons_succ, vtx_zero]

theorem vtx_length (x : X) (l : List X) : vtx x l l.length = pathEnd x l := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => exact ih y

/-- Remove consecutive repetitions from a path. -/
def compress [DecidableEq X] : X → List X → List X
  | _, [] => []
  | x, y :: l => if x = y then compress x l else y :: compress y l

/-- No two consecutive vertices coincide. -/
def NoStutter : X → List X → Prop
  | _, [] => True
  | x, y :: l => x ≠ y ∧ NoStutter y l

theorem pathEnd_compress [DecidableEq X] (x : X) (l : List X) :
    pathEnd x (compress x l) = pathEnd x l := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih =>
    by_cases h : x = y
    · subst y
      show pathEnd x (if x = x then compress x l else x :: compress x l) = pathEnd x l
      rw [if_pos rfl]; exact ih x
    · show pathEnd x (if x = y then compress x l else y :: compress y l) = pathEnd y l
      rw [if_neg h]; exact ih y

theorem pathCost_compress [DecidableEq X] (f : X → X → ℝ) (h0 : ∀ z, f z z = 0)
    (x : X) (l : List X) : pathCost f x (compress x l) = pathCost f x l := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih =>
    by_cases h : x = y
    · subst y
      show pathCost f x (if x = x then compress x l else x :: compress x l)
        = f x x + pathCost f x l
      rw [if_pos rfl, ih x, h0 x, zero_add]
    · show pathCost f x (if x = y then compress x l else y :: compress y l)
        = f x y + pathCost f y l
      rw [if_neg h]
      show f x y + pathCost f y (compress y l) = f x y + pathCost f y l
      rw [ih y]

theorem noStutter_compress [DecidableEq X] (x : X) (l : List X) :
    NoStutter x (compress x l) := by
  induction l generalizing x with
  | nil => exact True.intro
  | cons y l ih =>
    by_cases h : x = y
    · subst y
      show NoStutter x (if x = x then compress x l else x :: compress x l)
      rw [if_pos rfl]; exact ih x
    · show NoStutter x (if x = y then compress x l else y :: compress y l)
      rw [if_neg h]; exact And.intro h (ih y)

theorem vtx_ne (x : X) (l : List X) (h : NoStutter x l) :
    ∀ i, i < l.length → vtx x l i ≠ vtx x l (i + 1) := by
  induction l generalizing x with
  | nil => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | cons y l ih =>
    intro i hi
    have h' : x ≠ y ∧ NoStutter y l := h
    cases i with
    | zero =>
      show x ≠ vtx y l 0
      rw [vtx_zero]; exact h'.1
    | succ j =>
      exact ih y h'.2 j (Nat.lt_of_succ_lt_succ hi)

end Paths

section Electrical

/-- Zero-mass Kirchhoff equation at every interior vertex k+1 with k+1 < n. -/
def HarmonicInterior (n : ℕ) (c u : ℕ → ℝ) : Prop :=
  ∀ k, k + 1 < n →
    c k * (u (k + 1) - u k) + c (k + 1) * (u (k + 1) - u (k + 1 + 1)) = 0

/-- Conductances S / r_i (resistances r_i / S). -/
def seriesCond (r : ℕ → ℝ) (S : ℝ) (i : ℕ) : ℝ := S / r i

/-- Explicit limiting potential u_k = (1 + Σ_{i<k} r_i/S)/3. -/
def seriesPot (r : ℕ → ℝ) (S : ℝ) (k : ℕ) : ℝ := (1 + ∑ i ∈ range k, r i / S) / 3

theorem seriesPot_zero (r : ℕ → ℝ) (S : ℝ) : seriesPot r S 0 = 1 / 3 := by
  simp [seriesPot]

theorem seriesPot_succ_sub (r : ℕ → ℝ) (S : ℝ) (k : ℕ) :
    seriesPot r S (k + 1) - seriesPot r S k = r k / S / 3 := by
  unfold seriesPot; rw [sum_range_succ]; ring

theorem series_current (r : ℕ → ℝ) (S : ℝ) (hS : 0 < S) (k : ℕ) (hr : 0 < r k) :
    seriesCond r S k * (seriesPot r S (k + 1) - seriesPot r S k) = 1 / 3 := by
  rw [seriesPot_succ_sub]
  unfold seriesCond
  rw [show S / r k * (r k / S / 3) = (S * S⁻¹) * (r k * (r k)⁻¹) / 3 by ring,
    mul_inv_cancel₀ hS.ne', mul_inv_cancel₀ hr.ne']
  norm_num

theorem series_harmonic (m : ℕ) (r : ℕ → ℝ) (S : ℝ) (hS : 0 < S)
    (hr : ∀ i, i < m + 1 → 0 < r i) :
    HarmonicInterior (m + 1) (seriesCond r S) (seriesPot r S) := by
  intro k hk
  have h1 := series_current r S hS k (hr k (by omega))
  have h2 := series_current r S hS (k + 1) (hr (k + 1) hk)
  rw [show seriesCond r S (k + 1) * (seriesPot r S (k + 1) - seriesPot r S (k + 1 + 1))
      = -(seriesCond r S (k + 1) * (seriesPot r S (k + 1 + 1) - seriesPot r S (k + 1))) by ring,
    h1, h2]
  norm_num

/-- Elementary limit t ↑ D: if t^p ≤ B for all 0 ≤ t < D, then D^p ≤ B. -/
theorem rpow_le_of_forall_lt {p D B : ℝ} (hp : 0 < p) (hD : 0 < D)
    (h : ∀ t : ℝ, 0 ≤ t → t < D → t ^ p ≤ B) : D ^ p ≤ B := by
  obtain ⟨A, hA_def⟩ : ∃ A, A = D ^ p := ⟨_, rfl⟩
  rw [← hA_def]
  have hA : 0 < A := by rw [hA_def]; exact Real.rpow_pos_of_pos hD p
  by_contra hcon
  have hBA : B < A := not_le.mp hcon
  obtain ⟨q, hq_def⟩ : ∃ q : ℝ, q = (A - B) / (2 * A) := ⟨_, rfl⟩
  have hq : 0 < q := by rw [hq_def]; exact div_pos (by linarith) (by linarith)
  obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = q / p := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδ_def]; exact div_pos hq hp
  have hδp : δ * p = q := by
    rw [hδ_def, show q / p * p = q * (p * p⁻¹) by ring, mul_inv_cancel₀ hp.ne', mul_one]
  have h1δ : 0 < 1 + δ := by linarith
  have ht := h (D / (1 + δ)) (div_pos hD h1δ).le (div_lt_self hD (by linarith))
  rw [Real.div_rpow hD.le h1δ.le, ← hA_def] at ht
  obtain ⟨E, hE_def⟩ : ∃ E, E = (1 + δ) ^ p := ⟨_, rfl⟩
  rw [← hE_def] at ht
  have hE : 0 < E := by rw [hE_def]; exact Real.rpow_pos_of_pos h1δ p
  have hEe : E ≤ Real.exp q := by
    rw [hE_def, Real.rpow_def_of_pos h1δ, ← hδp, Real.exp_le_exp]
    have hl := Real.log_le_sub_one_of_pos h1δ
    exact mul_le_mul_of_nonneg_right (by linarith) hp.le
  have hpos : 0 < A / E := div_pos hA hE
  have hB : 0 < B := lt_of_lt_of_le hpos ht
  have hAE' : A ≤ B * E :=
    calc A = A / E * E := by
          rw [show A / E * E = A * (E * E⁻¹) by ring, mul_inv_cancel₀ hE.ne', mul_one]
      _ ≤ B * E := mul_le_mul_of_nonneg_right ht hE.le
  have h2 : A ≤ B * Real.exp q := le_trans hAE' (mul_le_mul_of_nonneg_left hEe hB.le)
  have hexp : Real.exp (-q) * Real.exp q = 1 := by
    rw [← Real.exp_add]; simp
  have hlow : 1 - q ≤ Real.exp (-q) := by
    have := Real.add_one_le_exp (-q); linarith
  have h3 : A * (1 - q) ≤ B :=
    calc A * (1 - q) ≤ A * Real.exp (-q) := mul_le_mul_of_nonneg_left hlow hA.le
      _ ≤ B * Real.exp q * Real.exp (-q) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = B * (Real.exp (-q) * Real.exp q) := by ring
      _ = B := by rw [hexp, mul_one]
  have hAq : A * q = (A - B) / 2 := by
    rw [hq_def, show A * ((A - B) / (2 * A)) = (A - B) / 2 * (A * A⁻¹) by ring,
      mul_inv_cancel₀ hA.ne', mul_one]
  have h4 : A * (1 - q) = A - (A - B) / 2 := by rw [mul_sub, mul_one, hAq]
  linarith

end Electrical

/-- Endpoint energy test: zero-mass limit of inequality (1) on a labelled
series path with unit endpoint masses. Only the crossing event from the first
to the last endpoint is retained. `u` is any solution of the limiting
equations (M+L)u = M·1_{last}. -/
def EndpointEnergyTest (X : Type*) [MetricSpace X] (p W : ℝ) : Prop :=
  ∀ (m : ℕ) (v : ℕ → X) (c u : ℕ → ℝ),
    (∀ i, i < m + 1 → 0 < c i) →
    HarmonicInterior (m + 1) c u →
    u 0 + c 0 * (u 0 - u 1) = 0 →
    u (m + 1) + c m * (u (m + 1) - u m) = 1 →
    ∀ t : ℝ, 0 ≤ t → t < dist (v 0) (v (m + 1)) →
      t ^ p * u 0 ≤ 2 * W ^ p * ∑ i ∈ range (m + 1), c i * dist (v i) (v (i + 1)) ^ p

section Metric

variable {X : Type*} [MetricSpace X]

/-- The snowflaked distance d^a. -/
def dpow (a : ℝ) (x y : X) : ℝ := dist x y ^ a

theorem dpow_nonneg (a : ℝ) (x y : X) : 0 ≤ dpow a x y := Real.rpow_nonneg dist_nonneg _

theorem dpow_symm (a : ℝ) (x y : X) : dpow a x y = dpow a y x := by
  unfold dpow; rw [dist_comm]

theorem rpow_sq_half (p z : ℝ) (hz : 0 ≤ z) : z ^ p = (z ^ (p / 2)) ^ 2 := by
  rw [← Real.rpow_two, ← Real.rpow_mul hz, show p / 2 * 2 = p by ring]

theorem dpow_sq (p : ℝ) (x y : X) : dist x y ^ p = (dpow (p / 2) x y) ^ 2 :=
  rpow_sq_half p (dist x y) dist_nonneg

/-- Series noncollapse: the test, applied to resistances r_i/S, gives the
factor 6 (crossing value 1/3, energy S^2, then t ↑ d). -/
theorem series_bound {p W : ℝ} (hT : EndpointEnergyTest X p W) (hp : 0 < p) (m : ℕ)
    (v : ℕ → X) (r : ℕ → ℝ) (hr : ∀ i, i < m + 1 → 0 < r i)
    (hrd : ∀ i, i < m + 1 → dist (v i) (v (i + 1)) ^ p = r i ^ 2)
    (hD : 0 < dist (v 0) (v (m + 1))) :
    dist (v 0) (v (m + 1)) ^ p ≤ 6 * W ^ p * (∑ i ∈ range (m + 1), r i) ^ 2 := by
  obtain ⟨S, hS_def⟩ : ∃ S, S = ∑ i ∈ range (m + 1), r i := ⟨_, rfl⟩
  rw [← hS_def]
  have hS : 0 < S := by
    rw [hS_def]
    exact sum_pos (fun i hi => hr i (mem_range.mp hi)) ⟨0, mem_range.mpr (by omega)⟩
  have hc : ∀ i, i < m + 1 → 0 < seriesCond r S i := fun i hi => div_pos hS (hr i hi)
  have hharm := series_harmonic m r S hS hr
  have h0 : seriesPot r S 0 + seriesCond r S 0 * (seriesPot r S 0 - seriesPot r S 1) = 0 := by
    have h' : seriesCond r S 0 * (seriesPot r S 1 - seriesPot r S 0) = 1 / 3 :=
      series_current r S hS 0 (hr 0 (by omega))
    rw [show seriesCond r S 0 * (seriesPot r S 0 - seriesPot r S 1)
        = -(seriesCond r S 0 * (seriesPot r S 1 - seriesPot r S 0)) by ring, h',
      seriesPot_zero]
    norm_num
  have hsum1 : ∑ i ∈ range (m + 1), r i / S = 1 := by
    have hmul : ∑ i ∈ range (m + 1), r i / S = (∑ i ∈ range (m + 1), r i) * S⁻¹ := by
      rw [sum_mul]
      exact sum_congr rfl (fun i _ => div_eq_mul_inv _ _)
    rw [hmul, ← hS_def, mul_inv_cancel₀ hS.ne']
  have hend : seriesPot r S (m + 1)
      + seriesCond r S m * (seriesPot r S (m + 1) - seriesPot r S m) = 1 := by
    rw [series_current r S hS m (hr m (by omega))]
    rw [show seriesPot r S (m + 1) = (1 + ∑ i ∈ range (m + 1), r i / S) / 3 from rfl, hsum1]
    norm_num
  have hE : ∑ i ∈ range (m + 1), seriesCond r S i * dist (v i) (v (i + 1)) ^ p = S ^ 2 := by
    have hterm : ∀ i ∈ range (m + 1),
        seriesCond r S i * dist (v i) (v (i + 1)) ^ p = S * r i := by
      intro i hi
      have hri := hr i (mem_range.mp hi)
      rw [hrd i (mem_range.mp hi)]
      unfold seriesCond
      rw [show S / r i * r i ^ 2 = S * (r i * (r i)⁻¹) * r i by ring,
        mul_inv_cancel₀ hri.ne', mul_one]
    rw [sum_congr rfl hterm, ← mul_sum, ← hS_def]
    ring
  have key : ∀ t : ℝ, 0 ≤ t → t < dist (v 0) (v (m + 1)) → t ^ p ≤ 6 * W ^ p * S ^ 2 := by
    intro t ht0 ht
    have := hT m v (seriesCond r S) (seriesPot r S) hc hharm h0 hend t ht0 ht
    rw [seriesPot_zero, hE] at this
    linarith
  exact rpow_le_of_forall_lt hp hD key

/-- Noncollapse along an arbitrary actual path: d(x,y)^p ≤ 6 W^p S^2,
where S = Σ d(x_{i-1},x_i)^{p/2}. -/
theorem noncollapse_path {p W : ℝ} (hT : EndpointEnergyTest X p W) (hp : 0 < p)
    (x y : X) (hxy : x ≠ y) (l : List X) (hl : pathEnd x l = y) :
    dist x y ^ p ≤ 6 * W ^ p * (pathCost (dpow (p / 2)) x l) ^ 2 := by
  classical
  have ha : (p / 2) ≠ 0 := (half_pos hp).ne'
  have h00 : ∀ z : X, dpow (p / 2) z z = 0 := by
    intro z; unfold dpow; rw [dist_self, Real.zero_rpow ha]
  obtain ⟨l', hl'⟩ : ∃ l', l' = compress x l := ⟨_, rfl⟩
  have hend' : pathEnd x l' = y := by rw [hl', pathEnd_compress, hl]
  have hcost' : pathCost (dpow (p / 2)) x l' = pathCost (dpow (p / 2)) x l := by
    rw [hl']; exact pathCost_compress _ h00 x l
  have hns : NoStutter x l' := by rw [hl']; exact noStutter_compress x l
  rw [← hcost']
  obtain ⟨m, hm⟩ : ∃ m, l'.length = m + 1 := by
    cases l' with
    | nil => exact absurd hend' hxy
    | cons z t => exact ⟨t.length, rfl⟩
  have hcostsum : pathCost (dpow (p / 2)) x l'
      = ∑ i ∈ range (m + 1), dpow (p / 2) (vtx x l' i) (vtx x l' (i + 1)) := by
    rw [pathCost_eq_sum, hm]
  have hv0 : vtx x l' 0 = x := vtx_zero x l'
  have hvm : vtx x l' (m + 1) = y := by rw [← hm, vtx_length, hend']
  have hne := vtx_ne x l' hns
  have hr : ∀ i, i < m + 1 → 0 < dpow (p / 2) (vtx x l' i) (vtx x l' (i + 1)) :=
    fun i hi => Real.rpow_pos_of_pos (dist_pos.mpr (hne i (by omega))) _
  have hrd : ∀ i, i < m + 1 → dist (vtx x l' i) (vtx x l' (i + 1)) ^ p
      = (dpow (p / 2) (vtx x l' i) (vtx x l' (i + 1))) ^ 2 :=
    fun i _ => dpow_sq p _ _
  have hD : 0 < dist (vtx x l' 0) (vtx x l' (m + 1)) := by
    rw [hv0, hvm]; exact dist_pos.mpr hxy
  have hb := series_bound hT hp m (vtx x l')
    (fun i => dpow (p / 2) (vtx x l' i) (vtx x l' (i + 1))) hr hrd hD
  rw [hv0, hvm] at hb
  rw [hcostsum]
  exact hb

/-- Noncollapse for the chain infimum: d(x,y)^p ≤ 6 W^p ρ(x,y)^2. -/
theorem noncollapse_rho {p W : ℝ} (hT : EndpointEnergyTest X p W) (hp : 0 < p)
    (x y : X) (hxy : x ≠ y) :
    dist x y ^ p ≤ 6 * W ^ p * rho (dpow (p / 2)) x y ^ 2 := by
  have hf : ∀ z w : X, 0 ≤ dpow (p / 2) z w := dpow_nonneg (p / 2)
  obtain ⟨K, hK_def⟩ : ∃ K, K = 6 * W ^ p := ⟨_, rfl⟩
  rw [← hK_def]
  have hpath : ∀ l : List X, pathEnd x l = y →
      dist x y ^ p ≤ K * (pathCost (dpow (p / 2)) x l) ^ 2 := by
    intro l hl; rw [hK_def]; exact noncollapse_path hT hp x y hxy l hl
  have hdp : 0 < dist x y ^ p := Real.rpow_pos_of_pos (dist_pos.mpr hxy) p
  have hK : 0 < K := by
    have h1 := hpath [y] rfl
    by_contra hk
    push_neg at hk
    nlinarith [sq_nonneg (pathCost (dpow (p / 2)) x [y])]
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  have hbound : Real.sqrt (dist x y ^ p) / Real.sqrt K ≤ rho (dpow (p / 2)) x y := by
    apply le_rho
    intro l hl
    have h1 := hpath l hl
    have hc := pathCost_nonneg _ hf x l
    have h2 : Real.sqrt (dist x y ^ p) ≤ Real.sqrt K * pathCost (dpow (p / 2)) x l := by
      calc Real.sqrt (dist x y ^ p) ≤ Real.sqrt (K * pathCost (dpow (p / 2)) x l ^ 2) :=
            Real.sqrt_le_sqrt h1
        _ = Real.sqrt K * pathCost (dpow (p / 2)) x l := by
            rw [Real.sqrt_mul hK.le, Real.sqrt_sq hc]
    calc Real.sqrt (dist x y ^ p) / Real.sqrt K
        = Real.sqrt (dist x y ^ p) * (Real.sqrt K)⁻¹ := div_eq_mul_inv _ _
      _ ≤ Real.sqrt K * pathCost (dpow (p / 2)) x l * (Real.sqrt K)⁻¹ :=
          mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hsK.le)
      _ = pathCost (dpow (p / 2)) x l * (Real.sqrt K * (Real.sqrt K)⁻¹) := by ring
      _ = pathCost (dpow (p / 2)) x l := by rw [mul_inv_cancel₀ hsK.ne', mul_one]
  have h3 : Real.sqrt (dist x y ^ p) ≤ Real.sqrt K * rho (dpow (p / 2)) x y := by
    calc Real.sqrt (dist x y ^ p)
        = Real.sqrt (dist x y ^ p) / Real.sqrt K * Real.sqrt K := by
          rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel₀ hsK.ne', mul_one]
      _ ≤ rho (dpow (p / 2)) x y * Real.sqrt K := mul_le_mul_of_nonneg_right hbound hsK.le
      _ = Real.sqrt K * rho (dpow (p / 2)) x y := mul_comm _ _
  have h4 : 0 ≤ Real.sqrt (dist x y ^ p) := Real.sqrt_nonneg _
  have h5 := mul_self_le_mul_self h4 h3
  rw [Real.mul_self_sqrt hdp.le] at h5
  calc dist x y ^ p
      ≤ Real.sqrt K * rho (dpow (p / 2)) x y * (Real.sqrt K * rho (dpow (p / 2)) x y) := h5
    _ = (Real.sqrt K * Real.sqrt K) * rho (dpow (p / 2)) x y ^ 2 := by ring
    _ = K * rho (dpow (p / 2)) x y ^ 2 := by rw [Real.mul_self_sqrt hK.le]

/-- Separation: ρ(x,y) > 0 for x ≠ y. -/
theorem rho_pos {p W : ℝ} (hT : EndpointEnergyTest X p W) (hp : 0 < p)
    (x y : X) (hxy : x ≠ y) : 0 < rho (dpow (p / 2)) x y := by
  have hb := noncollapse_rho hT hp x y hxy
  have hdp : 0 < dist x y ^ p := Real.rpow_pos_of_pos (dist_pos.mpr hxy) p
  rcases (rho_nonneg (dpow (p / 2)) (dpow_nonneg (p / 2)) x y).lt_or_eq with h | h
  · exact h
  · exfalso
    rw [← h] at hb
    have : 6 * W ^ p * (0:ℝ) ^ 2 = 0 := by ring
    linarith

/-- Bi-Lipschitz bound with explicit constant: d^{p/2} ≤ √6 · W^{p/2} · ρ. -/
theorem dpow_le_sqrt6_rho {p W : ℝ} (hT : EndpointEnergyTest X p W) (hp : 0 < p)
    (hW : 0 ≤ W) (x y : X) :
    dpow (p / 2) x y ≤ Real.sqrt 6 * W ^ (p / 2) * rho (dpow (p / 2)) x y := by
  have hR : 0 ≤ Real.sqrt 6 * W ^ (p / 2) * rho (dpow (p / 2)) x y :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hW _))
      (rho_nonneg _ (dpow_nonneg (p / 2)) x y)
  by_cases hxy : x = y
  · subst hxy
    have h0 : dpow (p / 2) x x = 0 := by
      unfold dpow; rw [dist_self, Real.zero_rpow (half_pos hp).ne']
    rw [h0]; exact hR
  · have h := noncollapse_rho hT hp x y hxy
    rw [rpow_sq_half p (dist x y) dist_nonneg, rpow_sq_half p W hW] at h
    have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hA : 0 ≤ dpow (p / 2) x y := dpow_nonneg (p / 2) x y
    have hsq : dpow (p / 2) x y ^ 2
        ≤ (Real.sqrt 6 * W ^ (p / 2) * rho (dpow (p / 2)) x y) ^ 2 := by
      rw [mul_pow, mul_pow, h6]; exact h
    calc dpow (p / 2) x y = Real.sqrt (dpow (p / 2) x y ^ 2) := (Real.sqrt_sq hA).symm
      _ ≤ Real.sqrt ((Real.sqrt 6 * W ^ (p / 2) * rho (dpow (p / 2)) x y) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = Real.sqrt 6 * W ^ (p / 2) * rho (dpow (p / 2)) x y := Real.sqrt_sq hR

/-- Main package: ρ is a metric, and ρ ≤ d^{p/2} ≤ √6 W^{p/2} ρ. -/
theorem rho_metric_bounds {p W : ℝ} (hT : EndpointEnergyTest X p W) (hp : 0 < p)
    (hW : 0 ≤ W) :
    (∀ x : X, rho (dpow (p / 2)) x x = 0) ∧
    (∀ x y : X, rho (dpow (p / 2)) x y = rho (dpow (p / 2)) y x) ∧
    (∀ x y z : X, rho (dpow (p / 2)) x z ≤ rho (dpow (p / 2)) x y + rho (dpow (p / 2)) y z) ∧
    (∀ x y : X, x ≠ y → 0 < rho (dpow (p / 2)) x y) ∧
    (∀ x y : X, rho (dpow (p / 2)) x y ≤ dpow (p / 2) x y) ∧
    (∀ x y : X, dpow (p / 2) x y ≤ Real.sqrt 6 * W ^ (p / 2) * rho (dpow (p / 2)) x y) :=
  ⟨fun x => rho_self _ (dpow_nonneg (p / 2)) x,
   fun x y => rho_symm _ (dpow_nonneg (p / 2)) (dpow_symm (p / 2)) x y,
   fun x y z => rho_triangle _ (dpow_nonneg (p / 2)) x y z,
   fun x y hxy => rho_pos hT hp x y hxy,
   fun x y => rho_le_edge _ (dpow_nonneg (p / 2)) x y,
   fun x y => dpow_le_sqrt6_rho hT hp hW x y⟩

end Metric

end

end MQPath

#print axioms MQPath.pathCost_append
#print axioms MQPath.pathCost_revPath
#print axioms MQPath.rho_le_edge
#print axioms MQPath.rho_symm
#print axioms MQPath.rho_triangle
#print axioms MQPath.pathCost_compress
#print axioms MQPath.series_harmonic
#print axioms MQPath.rpow_le_of_forall_lt
#print axioms MQPath.series_bound
#print axioms MQPath.noncollapse_path
#print axioms MQPath.noncollapse_rho
#print axioms MQPath.rho_pos
#print axioms MQPath.dpow_le_sqrt6_rho
#print axioms MQPath.rho_metric_bounds
