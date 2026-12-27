import Perfect.Wave

open Set MeasureTheory Filter Topology
noncomputable section

namespace PerfectCopies

private theorem next_choice {ι : Type} {K n : ℕ} (hK : 0 < K)
    (s : Finset ι) (f : ι → Finset (Fin K)) (hf : ∀ i ∈ s, (f i).card = n) :
    ∃ b : Fin K, ((s.filter (fun i ↦ b ∉ f i)).card : ℝ) ≤
        (1 - (n:ℝ)/K) * s.card := by
  let g (b : Fin K) := (s.filter (fun i ↦ b ∉ f i)).card
  have he : ∑ b, (g b : ℝ) = (s.card:ℝ) * (K-(n:ℝ)) := by
    calc
      _ = ∑ b, ∑ i ∈ s, if b ∉ f i then (1:ℝ) else 0 := by
            simp only [Finset.sum_boole, g]
      _ = ∑ _i ∈ s, ((K:ℝ)-n) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [Finset.sum_boole]
          have hc : Finset.univ.filter (fun b ↦ b ∉ f i) = (f i)ᶜ := by ext; simp
          rw [hc, Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _),
            Fintype.card_fin, hf i hi]
      _ = _ := by simp [nsmul_eq_mul, mul_sub]
  obtain ⟨b,hb⟩ := fin_mean hK he.le
  use b
  refine hb.trans_eq ?_
  field_simp

/-- Greedy selection hits an exponentially large fraction of any finite
family of equally sized subsets of a finite universe. -/
theorem greedy {ι : Type} {K n : ℕ} (hK : 0 < K) (hn : n ≤ K)
    (s : Finset ι) (f : ι → Finset (Fin K)) (hf : ∀ i ∈ s, (f i).card = n)
    (m : ℕ) :
    ∃ B : Finset (Fin K), ∃ U : Finset ι, B.card ≤ m ∧
      (U.card : ℝ) ≤ (1-(n:ℝ)/K)^m * s.card ∧
      ∀ i ∈ s, i ∉ U → ∃ b ∈ B, b ∈ f i := by
  induction m generalizing s with
  | zero => exact ⟨∅,s,by simp, by simp, fun _ hi h ↦ False.elim (h hi)⟩
  | succ m ih =>
    obtain ⟨b,hb⟩ := next_choice hK s f hf
    let s' := s.filter (fun i ↦ b ∉ f i)
    obtain ⟨B,U,hB,hU,hu⟩ :=
      ih s' (fun i hi ↦ hf i (Finset.mem_filter.mp hi).1)
    refine ⟨insert b B, U, (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hB 1), ?_, ?_⟩
    · have hpos : 0 ≤ 1 - (n:ℝ)/K := sub_nonneg.mpr
        ((div_le_one (by positivity : 0 < (K:ℝ))).mpr (by exact_mod_cast hn))
      rw [pow_succ, mul_assoc]
      exact hU.trans (mul_le_mul_of_nonneg_left hb (pow_nonneg hpos _))
    · intro i hi hui
      by_cases h : b ∈ f i
      · exact ⟨b,Finset.mem_insert_self _ _,h⟩
      obtain ⟨c,hc,hci⟩ := hu i (Finset.mem_filter.mpr ⟨hi,h⟩) hui
      exact ⟨c,Finset.mem_insert_of_mem hc,hci⟩

theorem num_bins {N : ℕ} (hN : 0 < N) : N^2 ≤ 12*N^6 := by
  have h : N^2 ≤ N^6 := Nat.pow_le_pow_right hN (by decide)
  omega

private theorem decay {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (m : ℕ) :
    (1-a)^m * (1+m*a) ≤ 1 := by
  have h : 0 ≤ 1-a := sub_nonneg.mpr ha'
  calc
    _ ≤ (1-a)^m * (1+a)^m := mul_le_mul_of_nonneg_left
          (one_add_mul_le_pow (by linarith : -2 ≤ a) m) (pow_nonneg h m)
    _ = ((1-a)*(1+a))^m := by rw [mul_pow]
    _ ≤ _ := pow_le_one₀ (by positivity) (by nlinarith [sq_nonneg a])

theorem greedy_bound {N M K n : ℕ} (hN : 0 < N) (hK : K = 12*N^6) (hn : n = N^2)
    {x : ℕ} (hx : x ≤ M*K) :
    (1-(n:ℝ)/K)^(96*N^5) * x ≤ 12*M/(N:ℝ)^2 := by
  subst n K
  let a := ((N^2:ℕ):ℝ)/((12*N^6:ℕ):ℝ)
  let m := 12*N^5
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1 := by
    unfold a
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast num_bins hN
  have he : (m:ℝ)*a = N := by
    unfold m a
    push_cast
    field_simp
  have hl : (1-a)^m ≤ 1/(N:ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith : (N:ℝ) ≤ 1+m*a)
      (pow_nonneg (sub_nonneg.mpr ha') m)) (decay ha.le ha' m)
  have hv : (1-a)^(96*N^5) ≤ (1/(N:ℝ))^8 := by
    rw [show 96*N^5 = m*8 by unfold m; ring, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr ha') _) hl _
  have hx' : (x:ℝ) ≤ (M:ℝ)*(12*N^6) := by exact_mod_cast hx
  refine le_trans (mul_le_mul hv hx' (by positivity) (by positivity)) ?_
  apply le_of_eq
  field_simp

end PerfectCopies
