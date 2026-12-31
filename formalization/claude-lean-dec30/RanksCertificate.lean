import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Rank321 chain certificates (module `RanksCertificate`)

We formalize the certificate check of Section 5 of rank321.

* Each row `i : Fin 3` has a list `U i` (scaled upper values) and a list `L i`
  (scaled lower values), stored as naturals. Infinite values are encoded by the
  caller as sentinels (`0` or a large number).
* A triple `k` is *feasible* (condition (2) of the paper) if `k i < length (U i)`
  for every `i` and `U_i[k_i] > L_j[k_j]` for every `i ≠ j`.
* A certificate is a list of words `(j, i, u)`. Starting from the lower bounds
  `b = 0`, a word is accepted when `j ≠ i`, `b j < length (L j)`,
  `u ≤ length (U i)` and every entry `U_i[t]` with `t < u` is at most
  `L_j[b_j]`. It then replaces `b i` by `u`.
* The validator also checks that `L i` is weakly increasing and that the
  lengths of `U i` and `L i` agree, and finally that some bound reaches the
  length of its row.

The main theorem `no_feasible` states that an accepted certificate rules out
every feasible triple. Everything is computable, so concrete instances can be
checked later with `decide`.
-/

namespace RanksCertificate

/-- Total list access with default `0`. -/
def nth : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => nth l n

/-- Boolean check that a list is weakly increasing. -/
def nondecr : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => decide (a ≤ b) && nondecr (b :: l)

theorem nondecr_step : ∀ (l : List ℕ) (t : ℕ), nondecr l = true →
    t + 1 < l.length → nth l t ≤ nth l (t + 1)
  | [], t, _, h => by
      have : t + 1 < 0 := h
      omega
  | [_], t, _, h => by
      have : t + 1 < 1 := h
      omega
  | a :: b :: l, 0, h, _ => by
      have h' := h
      simp only [nondecr, Bool.and_eq_true, decide_eq_true_eq] at h'
      show a ≤ b
      exact h'.1
  | a :: b :: l, s + 1, h, hl => by
      have h' := h
      simp only [nondecr, Bool.and_eq_true, decide_eq_true_eq] at h'
      have := nondecr_step (b :: l) s h'.2 (by simp only [List.length_cons] at hl ⊢; omega)
      show nth (b :: l) s ≤ nth (b :: l) (s + 1)
      exact this

theorem nondecr_mono (l : List ℕ) (h : nondecr l = true) :
    ∀ a c : ℕ, a ≤ c → c < l.length → nth l a ≤ nth l c
  | a, 0, hac, _ => by
      have : a = 0 := by omega
      subst this
      exact le_refl _
  | a, c + 1, hac, hc => by
      rcases Nat.lt_or_ge a (c + 1) with h1 | h1
      · exact le_trans (nondecr_mono l h a c (by omega) (by omega))
          (nondecr_step l c h hc)
      · have : a = c + 1 := by omega
        subst this
        exact le_refl _

/-- A certificate word `(j, i, u)`. -/
abbrev Upd := Fin 3 × Fin 3 × ℕ

/-- Feasible triples: condition (2). -/
def Feasible (U L : Fin 3 → List ℕ) (k : Fin 3 → ℕ) : Prop :=
  (∀ i, k i < (U i).length) ∧ ∀ i j, i ≠ j → nth (L j) (k j) < nth (U i) (k i)

/-- Admissibility of one word `j i u` with current lower bounds `b`. -/
def stepOK (U L : Fin 3 → List ℕ) (b : Fin 3 → ℕ) (j i : Fin 3) (u : ℕ) : Bool :=
  decide (j ≠ i) && decide (b j < (L j).length) && decide (u ≤ (U i).length) &&
    (List.range u).all (fun t => decide (nth (U i) t ≤ nth (L j) (b j)))

/-- Run a certificate. The result is `none` if some word is rejected. -/
def run (U L : Fin 3 → List ℕ) : (Fin 3 → ℕ) → List Upd → Option (Fin 3 → ℕ)
  | b, [] => some b
  | b, (j, i, u) :: cs =>
      if stepOK U L b j i u then run U L (Function.update b i u) cs else none

/-- The concrete validator. -/
def validate (U L : Fin 3 → List ℕ) (C : List Upd) : Bool :=
  decide (∀ i : Fin 3, (U i).length = (L i).length ∧ nondecr (L i) = true) &&
  (match run U L (fun _ => 0) C with
   | none => false
   | some b => decide (∃ i : Fin 3, (U i).length ≤ b i))

theorem step_sound (U L : Fin 3 → List ℕ)
    (hL : ∀ i : Fin 3, (U i).length = (L i).length ∧ nondecr (L i) = true)
    (k : Fin 3 → ℕ) (hk : Feasible U L k) (b : Fin 3 → ℕ) (hb : ∀ i, b i ≤ k i)
    (j i : Fin 3) (u : ℕ) (hc : stepOK U L b j i u = true) :
    ∀ x, Function.update b i u x ≤ k x := by
  simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hc
  obtain ⟨⟨⟨hji, _⟩, _⟩, hall⟩ := hc
  intro x
  rw [Function.update_apply]
  split
  next hx =>
    rw [hx]
    rcases Nat.lt_or_ge (k i) u with hlt | hge
    · have h1 := hall (k i) hlt
      have h2 : nth (L j) (b j) ≤ nth (L j) (k j) :=
        nondecr_mono (L j) (hL j).2 (b j) (k j) (hb j)
          (by rw [← (hL j).1]; exact hk.1 j)
      have h3 := hk.2 i j (Ne.symm hji)
      omega
    · exact hge
  next _ =>
    exact hb x

theorem run_sound (U L : Fin 3 → List ℕ)
    (hL : ∀ i : Fin 3, (U i).length = (L i).length ∧ nondecr (L i) = true)
    (k : Fin 3 → ℕ) (hk : Feasible U L k) :
    ∀ (cs : List Upd) (b b' : Fin 3 → ℕ), (∀ i, b i ≤ k i) →
      run U L b cs = some b' → ∀ i, b' i ≤ k i
  | [], b, b', hb, h => by
      simp only [run, Option.some.injEq] at h
      subst h
      exact hb
  | (j, i, u) :: cs, b, b', hb, h => by
      simp only [run] at h
      split at h
      next hs =>
        exact run_sound U L hL k hk cs _ b'
          (step_sound U L hL k hk b hb j i u hs) h
      next =>
        cases h

-- Scope: general soundness of the rank321 chain method. If `validate U L C`
-- returns `true` then no triple satisfies condition (2).
theorem no_feasible (U L : Fin 3 → List ℕ) (C : List Upd)
    (hv : validate U L C = true) : ¬ ∃ k, Feasible U L k := by
  rintro ⟨k, hk⟩
  unfold validate at hv
  rw [Bool.and_eq_true] at hv
  obtain ⟨h1, h2⟩ := hv
  have hL := of_decide_eq_true h1
  cases hr : run U L (fun _ => 0) C with
  | none =>
      have h3 : false = true := by rw [hr] at h2; exact h2
      exact absurd h3 (by decide)
  | some b =>
      have h3 : decide (∃ i : Fin 3, (U i).length ≤ b i) = true := by
        rw [hr] at h2; exact h2
      have hb := run_sound U L hL k hk C _ b (fun i => Nat.zero_le _) hr
      obtain ⟨i, hi⟩ := of_decide_eq_true h3
      have := hk.1 i
      have := hb i
      omega

end RanksCertificate

#print axioms RanksCertificate.no_feasible
