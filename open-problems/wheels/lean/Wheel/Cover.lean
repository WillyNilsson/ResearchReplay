import Wheel.Exterior

namespace Wheel
open Finset
variable {V W ι : Type*} {E : V → V → Prop} {F : W → W → Prop}
variable {m n k l : ℕ}

/-- An m-label k-fold coloring of the binary relation E. -/
def Cover (E : V → V → Prop) (m k : ℕ) : Prop :=
  ∃ L : V → Finset (Fin m), (∀ x, k ≤ (L x).card) ∧
    ∀ {x y}, E x y → Disjoint (L x) (L y)

theorem Cover.pull (h : Cover F m k) (f : V → W)
    (hf : ∀ {x y}, E x y → F (f x) (f y)) : Cover E m k := by
  obtain ⟨L,hL,hD⟩ := h
  exact ⟨L ∘ f, fun x => hL (f x), fun he => hD (hf he)⟩

theorem Cover.reindex [Fintype ι] (size : Fintype.card ι=m) (L : V → Finset ι)
    (hL : ∀ x, k ≤ (L x).card) (hD : ∀ {x y}, E x y → Disjoint (L x) (L y)) :
    Cover E m k := by
  let e : ι ≃ Fin m := Fintype.equivOfCardEq (by rw [size,Fintype.card_fin])
  exact ⟨fun x => (L x).map e.toEmbedding, fun x => by rw [card_map]; exact hL x,
    fun he => (disjoint_map _).mpr (hD he)⟩

theorem Cover.single [Fintype ι] (size : Fintype.card ι=m)
    (L : V → ι → Prop) (hL : ∀ x, ∃ i, L x i)
    (hD : ∀ {x y i}, E x y → L x i → L y i → False) : Cover E m 1 := by
  classical
  apply Cover.reindex size (fun x => univ.filter (L x))
  · intro x
    obtain ⟨i,hi⟩ := hL x
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  · intro x y he
    exact disjoint_left.mpr fun _ h h' => hD he (mem_filter.mp h).2 (mem_filter.mp h').2

theorem Cover.double [Fintype ι] (size : Fintype.card ι=m)
    (L : V → ι → Prop) (hL : ∀ x, ∃ i j, L x i ∧ L x j ∧ i≠j)
    (hD : ∀ {x y i}, E x y → L x i → L y i → False) : Cover E m 2 := by
  classical
  apply Cover.reindex size (fun x => univ.filter (L x))
  · intro x
    obtain ⟨i,j,hi,hj,hij⟩ := hL x
    exact one_lt_card_iff.mpr ⟨i,j,by simpa using hi,by simpa using hj,hij⟩
  · intro x y he
    exact disjoint_left.mpr fun _ h h' => hD he (mem_filter.mp h).2 (mem_filter.mp h').2

theorem Cover.zero (E : V → V → Prop) : Cover E 0 0 :=
  ⟨fun _ => ∅, fun _ => le_rfl, fun _ => disjoint_empty_left _⟩

theorem Cover.add (h : Cover E m k) (h' : Cover E n l) : Cover E (m+n) (k+l) := by
  obtain ⟨L,hL,hD⟩ := h
  obtain ⟨L',hL',hD'⟩ := h'
  apply Cover.reindex (ι := Fin m ⊕ Fin n) (by simp) (fun x => (L x).disjSum (L' x))
  · intro x
    rw [card_disjSum]
    exact Nat.add_le_add (hL x) (hL' x)
  · intro x y e
    apply disjoint_left.mpr
    rintro (i|i) h₁ h₂
    · exact disjoint_left.mp (hD e) (inl_mem_disjSum.mp h₁) (inl_mem_disjSum.mp h₂)
    · exact disjoint_left.mp (hD' e) (inr_mem_disjSum.mp h₁) (inr_mem_disjSum.mp h₂)

theorem Cover.repeat (h : Cover E m k) (t : ℕ) : Cover E (m*t) (k*t) := by
  induction t with
  | zero => simpa using Cover.zero E
  | succ t ih =>
    rw [Nat.mul_succ,Nat.mul_succ]
    exact ih.add h

theorem Cover.weaken (h : Cover E m k) (hm : m≤n) : Cover E n k := by
  obtain ⟨L,hL,hD⟩ := h
  let inc : Fin m ↪ Fin n := ⟨Fin.castLE hm, Fin.castLE_injective hm⟩
  exact ⟨fun x => (L x).map inc, fun x => by rw [card_map]; exact hL x,
    fun he => (disjoint_map _).mpr (hD he)⟩

theorem Split.cover (h : Split E (fun _ => True)) : Cover E 2 1 := by
  obtain ⟨f,hf⟩ := h
  apply Cover.single (ι := Bit) (by change Fintype.card (Fin 2) = 2; simp) (fun x i => f x=i)
  · exact fun x => ⟨_,rfl⟩
  · exact fun he h h' => hf trivial trivial he (h.trans h'.symm)

end Wheel

