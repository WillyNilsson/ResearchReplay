import MQBudget
import MQComparisonInput

/-!
# MQAssembly: integrated distortion theorem from raw finite inputs

The theorem `MQAssembly.distortion_of_raw_inputs` takes only raw data:

* a bound `A ≥ 1`;
* candidate sets `cand j` of `VariableSignList E H j`, one for each label `j`;
* coverage. In every infinite-dimensional submodule `M` and at every label
  `j` there is a finite outer law on lists. Each list in its support is a
  candidate and has its row directions in `M`. There are componentwise
  root-mean-square bounds in the form of `MQBudget.budget_base_eta`: three
  base bounds with sum `< 1/800`, and bounds `η_h` with sum `< 1/1600` for
  the comparison and spatial components;
* for every cross evaluation `T.dual w (S.primal v)` with labels `i ≠ j`
  and passing coefficients `v` and `w` (every component at most `1`), a
  certificate `MQComparisonInput.PairData` at `ξ = rate (min i j) / 8`.

Neither the aggregate budget `mean componentSecond < 1` nor the cross bound
`|T.dual w (S.primal v)| ≤ rate (min i j) / 8` is assumed. The budget is
derived by `MQBudget.budget_base_eta`. The cross bound is derived by
`MQComparisonInput.abs_le_of_pairData`, which goes through the checked
histogram and permutation estimate.

Remaining scope (not formalized here): the analytic construction of these
inputs for a concrete space. This means producing the lists, laws and
root-mean-square bounds in each subspace from the Gaussian and approximation
lemmas of the manuscript. It also means producing, for each cross evaluation,
the finite-coordinate certificate: the dimension `d`, the permutation and
weights, the histogram far-bin and shifted-overlap estimates, the projection
bounds and the approximation `|x - ∑ F * W F'| ≤ ξ/2`. Every certificate lives
in finitely many coordinates `Fin d`. No claim is made for all
superreflexive spaces.
-/

open scoped BigOperators

namespace MQAssembly

open Maurey

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

-- Scope: from the raw inputs described in the module docstring (bound `A ≥ 1`,
-- candidates, coverage with componentwise RMS budgets, `PairData` certificates
-- for every cross evaluation of passing coefficients), build a
-- `Maurey.VariableSignSystem`. Return arbitrary distortability of `E` together
-- with the simultaneous sequential-norm conclusion. The analytic construction
-- of the inputs is not part of this theorem.
theorem distortion_of_raw_inputs
    (A : ℝ) (hA : 1 ≤ A)
    (cand : (j : ℕ) → Set (VariableSignList E H j))
    (hcov : ∀ j (M : Submodule ℝ E), ¬ FiniteDimensional ℝ M →
      ∃ (m : ℕ) (law : FiniteLaw (Fin m)) (lists : Fin m → VariableSignList E H j)
        (base : Fin 3 → ℝ) (eta : Fin (j + 1) → ℝ),
        (∀ k, 0 ≤ base k) ∧ (∀ h, 0 ≤ eta h) ∧
        (∀ k, MQBudget.jointSecond law lists A (Sum.inl k) ≤ base k ^ 2) ∧
        (∀ h, MQBudget.jointSecond law lists A (Sum.inr (Sum.inl h)) ≤ eta h ^ 2) ∧
        (∀ h, MQBudget.jointSecond law lists A (Sum.inr (Sum.inr h)) ≤ eta h ^ 2) ∧
        (∑ k, base k < 1 / 800) ∧ (∑ h, eta h < 1 / 1600) ∧
        ∀ s, 0 < law.weight s →
          lists s ∈ cand j ∧ ∀ k, ((lists s).list.rows k).direction ∈ M)
    (hpair : ∀ i j, i ≠ j → ∀ S ∈ cand i, ∀ T ∈ cand j,
      ∀ v, (∀ c, S.list.components A c v ≤ 1) →
      ∀ w, (∀ c, T.list.components A c w ≤ 1) →
        Nonempty (MQComparisonInput.PairData (T.list.dual w (S.list.primal v)) A
          (rate (min i j) / 8))) :
    ArbitrarilyDistortable E ∧
      ∃ (L : ℕ → Seminorm ℝ E) (N : Seminorm ℝ E),
        (∀ i, IsEquivalentNorm (L i)) ∧ IsEquivalentNorm N ∧
        (∀ i, L i ≤ N) ∧ (∀ x, N x ≤ ‖x‖) ∧
        ∀ i (M : Submodule ℝ E), ¬ FiniteDimensional ℝ M →
          ∃ x ∈ M, N x = 1 ∧ L i x = 1 ∧ ∀ j, i ≠ j → L j x ≤ rate (min i j) / 2 := by
  let U : VariableSignSystem E H :=
    { bound := A
      one_le_bound := hA
      candidates := cand
      cross_pairing := fun i j hij S hS T hT v hv w hw =>
        MQComparisonInput.abs_le_of_pairData (hpair i j hij S hS T hT v hv w hw)
      coverage := by
        intro j M hM
        obtain ⟨m, law, lists, base, eta, hb0, he0, hbase, hcomp, hspat, hbs, hes,
          hsupp⟩ := hcov j M hM
        exact ⟨m, law, lists,
          (MQBudget.budget_base_eta law lists A base eta hb0 he0 hbase hcomp hspat
            hbs hes).2, hsupp⟩ }
  exact ⟨U.arbitraryDistortion, U.exists_sequential_norms⟩

end MQAssembly

#print axioms MQAssembly.distortion_of_raw_inputs
