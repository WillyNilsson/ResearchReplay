import Scale.Exact

/-! Translate the counting criterion into the binomial tail. -/
namespace Scale
open Finset
variable {k L : ℕ}

theorem tail_choose (k L : ℕ) :
    tail k L = ∑ j ∈ Ioc L k, k.choose j := by
  let s := univ.filter fun A : Finset (Fin k) ↦ L < A.card
  have maps : Set.MapsTo card (s : Set (Finset (Fin k))) (Ioc L k) := by
    intro A h
    have ha : L < A.card := by simpa [s] using h
    exact mem_Ioc.mpr ⟨ha,by simpa using card_le_univ A⟩
  change s.card = _
  rw [card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro j hj
  have hL := (mem_Ioc.mp hj).1
  have he : s.filter (fun A ↦ A.card = j) =
      univ.filter (fun A : Finset (Fin k) ↦ A.card = j) := by
    ext A
    simp only [s,mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun h ↦ ⟨by omega,h⟩⟩
  rw [he,← Fintype.card_subtype,Fintype.card_finset_len,Fintype.card_fin]

theorem exact_binomial (hL : 0 < L)
    (small : 2*k*(∑ j ∈ Ioc L k, k.choose j) < 2^k) : Exact k L (k+1) :=
  exact_at hL (by rwa [tail_choose])

private theorem small_linear (k : ℕ) (hk : 3 ≤ k) : 2*k < 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [pow_succ 2 k]
    omega

theorem exact_next (hL : 2 ≤ L) : Exact (L+1) L (L+2) := by
  apply exact_binomial (by omega)
  have he : Ioc L (L+1) = {L+1} := by
    ext x; simp only [mem_Ioc,mem_singleton]; omega
  simpa only [he,sum_singleton,Nat.choose_self,mul_one] using small_linear (L+1) (by omega)

theorem exact_large_scale (hL : 0 < L) (hk : k ≤ L) : Exact k L (k+1) := by
  apply exact_binomial hL
  have he : Ioc L k = ∅ := by
    ext x; simp only [mem_Ioc,notMem_empty,iff_false]; omega
  simp only [he,sum_empty,mul_zero]
  exact Nat.pow_pos (by decide)

end Scale
