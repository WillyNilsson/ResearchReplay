import Scale.Fold

/-! Order-statistic bits, written using counts to avoid choosing tie orders. -/
namespace Scale
variable {L k : ℕ}

def low (L : ℕ) (x : Point k) (i : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun j ↦ fold (L*(k+1)) (x j) ≤ L*i

def bits (L : ℕ) (x : Point k) (i : ℕ) : Bool :=
  decide (i ≤ (low L x i).card)

def Descent (b : ℕ → Bool) (i : ℕ) : Prop := b i = true ∧ b (i+1) = false

@[simp] theorem low_mem {x : Point k} (i : ℕ) (j : Fin k) :
    j ∈ low L x i ↔ fold (L*(k+1)) (x j) ≤ L*i := by simp [low]

@[simp] theorem bits_zero (L : ℕ) (x : Point k) : bits L x 0 = true := by simp [bits]

theorem bits_false (L : ℕ) (x : Point k) {i : ℕ} (hi : k < i) :
    bits L x i = false := by
  have hh : (low L x i).card ≤ k := by simpa using Finset.card_le_univ (low L x i)
  simp [bits, lt_of_le_of_lt hh hi]

theorem bits_period (L : ℕ) (x z : Point k) :
    bits L (fun j ↦ x j + ((2*(L*(k+1)):ℕ):ℤ)*z j) = bits L x := by
  funext i
  simp only [bits,low,fold_period]

theorem descent_le {x : Point k} {i : ℕ} (hd : Descent (bits L x) i) : i ≤ k := by
  by_contra! h
  have := hd.1
  simp [bits_false _ _ h] at this

theorem descent_bands {x : Point k} {i : ℕ} (hd : Descent (bits L x) i)
    (j : Fin k) :
    fold (L*(k+1)) (x j) ≤ L*i ∨ L*i+L < fold (L*(k+1)) (x j) := by
  simp only [Descent, bits, decide_eq_true_eq, decide_eq_false_iff_not] at hd
  have sub : low L x i ⊆ low L x (i+1) := by
    intro w
    simp only [low_mem, Nat.mul_succ]
    omega
  have he : low L x i = low L x (i+1) :=
    Finset.eq_of_subset_of_card_le sub (by omega)
  by_cases h : j ∈ low L x i
  · exact .inl ((low_mem i j).mp h)
  rw [he, low_mem, Nat.mul_succ L i] at h
  exact .inr (by omega)

def difference (s : Finset ℕ) (b b' : ℕ → Bool) :=
  (s.filter fun i ↦ b i ≠ b' i).card

theorem diff_mono {b b' : ℕ → Bool} {s s' : Finset ℕ} (hs : s ⊆ s') :
    difference s b b' ≤ difference s' b b' :=
  Finset.card_le_card (fun i hi ↦ by
    obtain ⟨h,h₁⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hs h,h₁⟩)

theorem crossed {x y : Point k} {i : ℕ} (h : bits L x i ≠ bits L y i) :
    ∃ j, (fold (L*(k+1)) (x j) ≤ L*i ∧ L*i < fold (L*(k+1)) (y j)) ∨
      (fold (L*(k+1)) (y j) ≤ L*i ∧ L*i < fold (L*(k+1)) (x j)) := by
  by_contra! hh
  have he : low L x i = low L y i := by
    ext j
    specialize hh j
    simp only [low_mem]
    omega
  exact h (by simp only [bits,he])

theorem diff_bound (hL : 0 < L) (x y : Point k) (s : Finset ℕ) :
    difference s (bits L x) (bits L y) ≤ rho x y := by
  let T := L*(k+1)
  have ht : 0 < T := Nat.mul_pos hL (Nat.succ_pos k)
  let A := s.filter fun i ↦ bits L x i ≠ bits L y i
  let B (j : Fin k) := Finset.Ico (min (fold T (x j)) (fold T (y j)))
                                     (max (fold T (x j)) (fold T (y j)))
  have sub : A.image (L*·) ⊆ Finset.univ.biUnion B := by
    intro t ht'
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht'
    obtain ⟨j,hj⟩ := crossed (Finset.mem_filter.mp hi).2
    refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,?_⟩
    simp only [B,Finset.mem_Ico,T]
    omega
  change A.card ≤ _
  rw [← Finset.card_image_of_injective A (show Function.Injective (L*·) from
    fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hL h)]
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
  apply Finset.sum_le_sum
  intro j _
  simp only [B,Nat.card_Ico]
  have h := fold_bound ht (x j) (y j)
  have h' := fold_bound ht (y j) (x j)
  omega

end Scale
