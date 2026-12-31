import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# MQConcat: reversible path-mass gluing

A path is a nonempty list of states `i₀ :: [i₁, …, i_k]`. Its mass, as in (q:mass), is
  `π i₀ / (1 + Λ i_k) * ∏_{ℓ=1}^k b_{i_{ℓ-1} i_ℓ} / (1 + Λ i_{ℓ-1})`.
The product is defined recursively (`E`). Here `Λ` is an arbitrary penalty function on states.
The paper's choice `Λ i = ∑_{j ≠ i} b i j` is the special case `penalty` below.
Consecutive vertices need not be distinct: the identities hold for all lists.
We never divide by edge rates `b i j`. We divide only by `π` at the two cut states, which we
assume to be nonzero.

Outside scope (not formalized): the first-cut combinatorics of (q:factor). This covers the
existence and uniqueness of the first crossing of displacement `≥ s` from either end, the
"successful" ordering of the two cuts, and summation over all prefixes to replace `π_i` by `μ_i`.
We prove only the deterministic per-path gluing identity that this summation uses.
-/

namespace MQConcat

variable {S : Type*}

/-- Last vertex of the path `i :: l`. -/
def lastV : S → List S → S
  | i, [] => i
  | _, j :: l => lastV j l

/-- Edge product `∏ b_{i_{ℓ-1} i_ℓ} / (1 + Λ_{i_{ℓ-1}})` along the path `i :: l`. -/
noncomputable def E (b : S → S → ℝ) (lam : S → ℝ) : S → List S → ℝ
  | _, [] => 1
  | i, j :: l => b i j / (1 + lam i) * E b lam j l

/-- Path mass (q:mass) of a vertex list (the empty list gets mass `0`). -/
noncomputable def mass (pi : S → ℝ) (b : S → S → ℝ) (lam : S → ℝ) : List S → ℝ
  | [] => 0
  | i :: l => pi i / (1 + lam (lastV i l)) * E b lam i l

/-- Stationary prefix mass without the terminal clock factor. -/
noncomputable def prefMass (pi : S → ℝ) (b : S → S → ℝ) (lam : S → ℝ) (i : S) (l : List S) : ℝ :=
  pi i * E b lam i l

/-- The paper's penalty `Λ_i = ∑_{j ≠ i} b_{ij}` on a finite state space. -/
noncomputable def penalty [Fintype S] [DecidableEq S] (b : S → S → ℝ) (i : S) : ℝ :=
  (Finset.univ.erase i).sum (fun j => b i j)

theorem lastV_append (i : S) (l1 l2 : List S) :
    lastV i (l1 ++ l2) = lastV (lastV i l1) l2 := by
  induction l1 generalizing i with
  | nil => rfl
  | cons j l ih => simp only [List.cons_append, lastV, ih]

theorem E_append (b : S → S → ℝ) (lam : S → ℝ) (i : S) (l1 l2 : List S) :
    E b lam i (l1 ++ l2) = E b lam i l1 * E b lam (lastV i l1) l2 := by
  induction l1 generalizing i with
  | nil => simp [E, lastV]
  | cons j l ih =>
    rw [List.cons_append]
    simp only [E, lastV]
    rw [ih]
    ring

theorem reverse_cons_eq (y : S) (ls : List S) :
    ∃ r, (y :: ls).reverse = lastV y ls :: r ∧ lastV (lastV y ls) r = y := by
  induction ls generalizing y with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons z l ih =>
    obtain ⟨r, hr, hl⟩ := ih z
    refine ⟨r ++ [y], ?_, ?_⟩
    · rw [List.reverse_cons, hr]
      rfl
    · show lastV (lastV z l) (r ++ [y]) = y
      rw [lastV_append, hl]
      rfl

-- Scope: reversal invariance of (q:mass) from detailed balance, for every list.
theorem mass_reverse (pi : S → ℝ) (b : S → S → ℝ) (lam : S → ℝ)
    (hdb : ∀ i j, pi i * b i j = pi j * b j i) (p : List S) :
    mass pi b lam p.reverse = mass pi b lam p := by
  cases p with
  | nil => rfl
  | cons i l =>
    induction l generalizing i with
    | nil => rfl
    | cons j l ih =>
      obtain ⟨r, hr, hl⟩ := reverse_cons_eq j l
      have ih' := ih j
      rw [hr] at ih'
      rw [List.reverse_cons, hr, List.cons_append]
      simp only [mass] at ih' ⊢
      rw [hl] at ih'
      rw [lastV_append, E_append, hl]
      simp only [lastV, E]
      linear_combination (b j i / (1 + lam i)) * ih'
        - (E b lam j l / (1 + lam (lastV j l)) / (1 + lam i)) * hdb i j

-- Scope: gluing identity. Whole = prefix (x … c) ++ middle (c … d) ++ reversed suffix (d … y).
-- Its mass equals mass(middle) * prefMass(prefix)/π c * prefMass(suffix)/π d.
theorem glue (pi : S → ℝ) (b : S → S → ℝ) (lam : S → ℝ)
    (hdb : ∀ i j, pi i * b i j = pi j * b j i)
    (x c y : S) (lp lm ls : List S)
    (hpre : lastV x lp = c) (hsuf : lastV y ls = lastV c lm)
    (hc : pi c ≠ 0) (hd : pi (lastV c lm) ≠ 0) :
    mass pi b lam ((x :: lp) ++ lm ++ (y :: ls).reverse.tail)
      = mass pi b lam (c :: lm) * (prefMass pi b lam x lp / pi c)
          * (prefMass pi b lam y ls / pi (lastV c lm)) := by
  obtain ⟨r, hr, hl⟩ := reverse_cons_eq y ls
  have key := mass_reverse pi b lam hdb (y :: ls)
  rw [hr] at key
  have hl' : lastV (lastV c lm) r = y := by rw [← hsuf]; exact hl
  rw [hr, List.tail_cons]
  simp only [List.cons_append, List.append_assoc, mass, prefMass] at key ⊢
  rw [hl, hsuf] at key
  rw [lastV_append, lastV_append, E_append, E_append, hpre, hl']
  have h1 : pi c / pi c = 1 := div_self hc
  have h2 : pi (lastV c lm) / pi (lastV c lm) = 1 := div_self hd
  linear_combination
    (-(pi x * E b lam x lp * E b lam c lm * E b lam (lastV c lm) r / (1 + lam y))) * h2
    + (pi x * E b lam x lp * E b lam c lm / pi (lastV c lm)) * key
    - (pi x * E b lam x lp * E b lam c lm * (pi y / (1 + lam (lastV c lm)) * E b lam y ls)
        / pi (lastV c lm)) * h1

-- Scope: the middle list has zero edges (a single cut vertex c).
theorem glue_zero (pi : S → ℝ) (b : S → S → ℝ) (lam : S → ℝ)
    (hdb : ∀ i j, pi i * b i j = pi j * b j i)
    (x c y : S) (lp ls : List S)
    (hpre : lastV x lp = c) (hsuf : lastV y ls = c) (hc : pi c ≠ 0) :
    mass pi b lam ((x :: lp) ++ (y :: ls).reverse.tail)
      = pi c / (1 + lam c) * (prefMass pi b lam x lp / pi c)
          * (prefMass pi b lam y ls / pi c) := by
  have h := glue pi b lam hdb x c y lp [] ls hpre hsuf hc hc
  rw [List.append_nil] at h
  rw [h]
  simp only [mass, lastV, E, mul_one]

-- Scope: the gluing identity with the paper's penalty Λ_i = ∑_{j≠i} b_{ij}.
theorem glue_penalty [Fintype S] [DecidableEq S] (pi : S → ℝ) (b : S → S → ℝ)
    (hdb : ∀ i j, pi i * b i j = pi j * b j i)
    (x c y : S) (lp lm ls : List S)
    (hpre : lastV x lp = c) (hsuf : lastV y ls = lastV c lm)
    (hc : pi c ≠ 0) (hd : pi (lastV c lm) ≠ 0) :
    mass pi b (penalty b) ((x :: lp) ++ lm ++ (y :: ls).reverse.tail)
      = mass pi b (penalty b) (c :: lm) * (prefMass pi b (penalty b) x lp / pi c)
          * (prefMass pi b (penalty b) y ls / pi (lastV c lm)) :=
  glue pi b (penalty b) hdb x c y lp lm ls hpre hsuf hc hd

end MQConcat

#print axioms MQConcat.mass_reverse
#print axioms MQConcat.glue
#print axioms MQConcat.glue_zero
#print axioms MQConcat.glue_penalty
