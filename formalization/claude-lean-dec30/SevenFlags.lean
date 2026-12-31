import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# SevenFlags: bases adapted to two opposite flags

This is the abstract linear-algebra lemma from Section 4 of the manuscript.
It covers the step "Choose a basis `e_{i,k}` ...; these form a basis ...; consequently (3)".

The geometric input is outside the scope of this file. That input is the dimension count
`max(0, m - a - b)`, which comes from Riemann–Roch on the line. Here it is isolated as the
hypothesis `hdim`: for `a, b ≤ m` we assume `finrank (F a ⊓ G b) = m - a - b`, using
truncated subtraction on `ℕ`.
-/

namespace SevenFlags

open Module Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
/-- The triangularity step: a vanishing combination whose coefficients below `k` vanish
also has vanishing coefficient at `k`. This holds when `e k ∉ F (k+1)`. -/
lemma coeff_zero_of_lower {m : ℕ} (F : ℕ → Submodule K V) (hF : Antitone F)
    (e : Fin m → V) (hmem : ∀ i : Fin m, e i ∈ F i)
    (s : Finset (Fin m)) (g : Fin m → K) (hs : ∑ i ∈ s, g i • e i = 0)
    (k : Fin m) (hk : k ∈ s) (hlt : ∀ i ∈ s, i < k → g i = 0)
    (hnot : e k ∉ F ((k : ℕ) + 1)) : g k = 0 := by
  have hrest : ∑ i ∈ s.erase k, g i • e i ∈ F ((k : ℕ) + 1) := by
    apply Submodule.sum_mem
    intro i hi
    rcases Finset.mem_erase.mp hi with ⟨hik, his⟩
    rcases lt_or_gt_of_ne hik with h | h
    · rw [hlt i his h, zero_smul]
      exact Submodule.zero_mem _
    · apply Submodule.smul_mem
      have h' : (k : ℕ) + 1 ≤ (i : ℕ) := Nat.succ_le_of_lt (Fin.lt_def.mp h)
      exact hF h' (hmem i)
  have hsplit := Finset.add_sum_erase s (fun i => g i • e i) hk
  rw [hs] at hsplit
  have hgk : g k • e k ∈ F ((k : ℕ) + 1) := by
    have h2 : g k • e k = -(∑ i ∈ s.erase k, g i • e i) :=
      eq_neg_of_add_eq_zero_left hsplit
    rw [h2]
    exact Submodule.neg_mem _ hrest
  by_contra hne
  apply hnot
  have h3 := Submodule.smul_mem _ (g k)⁻¹ hgk
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h3

/- Scope: the opposite-flags adapted basis lemma over an arbitrary field.
`F` and `G` are antitone families of subspaces of `V`, and `m = finrank V`.
We assume `finrank (F a ⊓ G b) = m - a - b` (truncated) for `a, b ≤ m`.
Then there are nonzero vectors `e k ∈ F k ⊓ G (m-1-k)` for `k < m` with these properties:
they are linearly independent, the tails `{e k : a ≤ k}` span `F a`, and the initial blocks
`{e k : k < m - b}` span `G b`. -/
theorem exists_adapted_basis (m : ℕ) (hm : finrank K V = m)
    (F G : ℕ → Submodule K V) (hF : Antitone F) (hG : Antitone G)
    (hdim : ∀ a b : ℕ, a ≤ m → b ≤ m →
      finrank K (F a ⊓ G b : Submodule K V) = m - a - b) :
    ∃ e : Fin m → V, (∀ k, e k ≠ 0) ∧
      (∀ k : Fin m, e k ∈ F k ⊓ G (m - 1 - k)) ∧
      LinearIndependent K e ∧
      (∀ a, a ≤ m → span K (e '' {k | a ≤ (k : ℕ)}) = F a) ∧
      (∀ b, b ≤ m → span K (e '' {k | (k : ℕ) + b < m}) = G b) := by
  -- the zeroth members are the whole space
  have h00 := hdim 0 0 (Nat.zero_le _) (Nat.zero_le _)
  have htop : F 0 ⊓ G 0 = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [h00, hm]; simp)
  have hF0 : F 0 = ⊤ := by
    rw [eq_top_iff, ← htop]
    exact inf_le_left
  have hG0 : G 0 = ⊤ := by
    rw [eq_top_iff, ← htop]
    exact inf_le_right
  have hrankF : ∀ a, a ≤ m → finrank K (F a) = m - a := by
    intro a ha
    have h := hdim a 0 ha (Nat.zero_le _)
    rw [hG0, inf_top_eq] at h
    omega
  have hrankG : ∀ b, b ≤ m → finrank K (G b) = m - b := by
    intro b hb
    have h := hdim 0 b (Nat.zero_le _) hb
    rw [hF0, top_inf_eq] at h
    omega
  -- existence of the vectors
  have hex : ∀ k : Fin m, ∃ v, v ∈ F k ⊓ G (m - 1 - k) ∧ v ≠ 0 := by
    intro k
    have hk := k.2
    have h1 := hdim k (m - 1 - k) (by omega) (by omega)
    have hne : F k ⊓ G (m - 1 - k) ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at h1
      omega
    exact Submodule.exists_mem_ne_zero_of_ne_bot hne
  choose e he hne0 using hex
  have hmemF : ∀ k : Fin m, e k ∈ F k := fun k => (Submodule.mem_inf.mp (he k)).1
  have hmemG : ∀ k : Fin m, e k ∈ G (m - 1 - k) := fun k => (Submodule.mem_inf.mp (he k)).2
  -- the next condition kills the solution
  have hnot : ∀ k : Fin m, e k ∉ F ((k : ℕ) + 1) := by
    intro k hk'
    have hk := k.2
    have h1 := hdim ((k : ℕ) + 1) (m - 1 - k) (by omega) (by omega)
    have h0 : finrank K (F ((k : ℕ) + 1) ⊓ G (m - 1 - k) : Submodule K V) = 0 := by
      rw [h1]; omega
    rw [Submodule.finrank_eq_zero] at h0
    have hin : e k ∈ F ((k : ℕ) + 1) ⊓ G (m - 1 - k) :=
      Submodule.mem_inf.mpr ⟨hk', hmemG k⟩
    rw [h0, Submodule.mem_bot] at hin
    exact hne0 k hin
  -- linear independence
  have hli : LinearIndependent K e := by
    rw [linearIndependent_iff']
    intro s g hs
    have key : ∀ n : ℕ, ∀ i ∈ s, (i : ℕ) < n → g i = 0 := by
      intro n
      induction n with
      | zero => intro i _ h; omega
      | succ n ih =>
        intro k hk hkn
        by_cases h : (k : ℕ) < n
        · exact ih k hk h
        · have h' : (k : ℕ) = n := by omega
          have hlt : ∀ i ∈ s, i < k → g i = 0 := by
            intro i hi hik
            have := Fin.lt_def.mp hik
            exact ih i hi (by omega)
          exact coeff_zero_of_lower F hF e hmemF s g hs k hk hlt (hnot k)
    intro i hi
    exact key ((i : ℕ) + 1) i hi (Nat.lt_succ_self _)
  refine ⟨e, hne0, he, hli, ?_, ?_⟩
  · -- tails span the first flag
    intro a ha
    obtain ⟨φ, hφi, hφv⟩ : ∃ φ : Fin (m - a) → Fin m, Function.Injective φ ∧
        ∀ j, ((φ j : Fin m) : ℕ) = a + j :=
      ⟨fun j => ⟨a + j.val, by have := j.2; omega⟩, fun x y hxy => by
        apply Fin.ext
        have h1 : a + x.val = a + y.val := congrArg Fin.val hxy
        omega, fun j => rfl⟩
    have hle : span K (e '' {k | a ≤ (k : ℕ)}) ≤ F a := by
      rw [Submodule.span_le]
      rintro _ ⟨k, hk, rfl⟩
      exact hF (show a ≤ (k : ℕ) from hk) (hmemF k)
    have hsub : span K (Set.range (e ∘ φ)) ≤ span K (e '' {k | a ≤ (k : ℕ)}) := by
      apply Submodule.span_mono
      rintro _ ⟨j, rfl⟩
      exact ⟨φ j, show a ≤ ((φ j : Fin m) : ℕ) by rw [hφv]; omega, rfl⟩
    have hrank : finrank K (span K (Set.range (e ∘ φ))) = finrank K (F a) := by
      rw [finrank_span_eq_card (hli.comp φ hφi), Fintype.card_fin, hrankF a ha]
    have heq := Submodule.eq_of_le_of_finrank_eq (hsub.trans hle) hrank
    exact le_antisymm hle (by rw [← heq]; exact hsub)
  · -- initial blocks span the second flag
    intro b hb
    obtain ⟨φ, hφi, hφv⟩ : ∃ φ : Fin (m - b) → Fin m, Function.Injective φ ∧
        ∀ j, ((φ j : Fin m) : ℕ) = j :=
      ⟨fun j => ⟨j.val, by have := j.2; omega⟩, fun x y hxy => by
        apply Fin.ext
        have h1 := congrArg (fun z : Fin m => z.val) hxy
        exact h1, fun j => rfl⟩
    have hle : span K (e '' {k | (k : ℕ) + b < m}) ≤ G b := by
      rw [Submodule.span_le]
      rintro _ ⟨k, hk, rfl⟩
      have hk' : (k : ℕ) + b < m := hk
      exact hG (show b ≤ m - 1 - (k : ℕ) by omega) (hmemG k)
    have hsub : span K (Set.range (e ∘ φ)) ≤ span K (e '' {k | (k : ℕ) + b < m}) := by
      apply Submodule.span_mono
      rintro _ ⟨j, rfl⟩
      refine ⟨φ j, ?_, rfl⟩
      show ((φ j : Fin m) : ℕ) + b < m
      rw [hφv]
      have := j.2
      omega
    have hrank : finrank K (span K (Set.range (e ∘ φ))) = finrank K (G b) := by
      rw [finrank_span_eq_card (hli.comp φ hφi), Fintype.card_fin, hrankG b hb]
    have heq := Submodule.eq_of_le_of_finrank_eq (hsub.trans hle) hrank
    exact le_antisymm hle (by rw [← heq]; exact hsub)

end SevenFlags

-- Scope: abstract opposite-flags adapted basis lemma (dimension count assumed as `hdim`).
#print axioms SevenFlags.exists_adapted_basis
