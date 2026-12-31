module

public import Nilsson.Slice

/-! Section 7.2, Lemma 13 of selmer-patterns/selmer.tex, with a threshold
chosen before the spaces, their dimensions and the bilinear operation. -/
@[expose] public section
noncomputable section
namespace Nilsson.Obstruction
open scoped Classical
open Module

variable {I : Type*} [Fintype I] [DecidableEq I] (D : I → Type*)
  [∀ i, LinearOrder (D i)] [∀ i, Fintype (D i)]

/-- On uniform, independently chosen ordered independent tuples, the probability
that any nonempty sum of upper entries has rank at most r on the varying
control subspace tends uniformly to zero. -/
theorem ramsey (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∀ (W : I → Type*) [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
      [∀ i, Fintype (W i)], (∀ i, n ≤ finrank F (W i)) →
      ∀ b : Output W, (∀ i A B, b i A B = b i B A) → (∀ i A, b i A A = (A i).val) →
      Nonempty (Sample D W) ∧
        Box.density (fun ω : Sample D W => ∃ s : Pattern D,
          low D W b s r (fun i => (ω i).val)) < ε := by
  let d := Finset.univ.sup (fun i => Fintype.card (D i))
  have hd (i : I) : Fintype.card (D i) ≤ d := Finset.le_sup
    (f := fun i => Fintype.card (D i)) (Finset.mem_univ i)
  obtain ⟨L,hl⟩ := fits_exists r
  obtain ⟨δ,hδ,he⟩ := pair_sampling_eps (Fintype.card (Pattern D)) ε hε
  obtain ⟨n,hn,ht⟩ := size_cutoff d L δ hδ
  refine ⟨n, ?_⟩
  intro W _ _ _ dim b hs diagonal
  have : Nonempty (Sample D W) :=
    ⟨fun i => Classical.choice (tuple_exists (D i) (W i) ((hd i).trans (hn.trans (dim i))))⟩
  refine ⟨inferInstance, ?_⟩
  choose t hmem using fun s : Pattern D => s.property
  let i (s : Pattern D) := (t s).1
  let a (s : Pattern D) : D (i s) := (t s).2.val.1
  let c (s : Pattern D) : D (i s) := (t s).2.val.2
  have hac (s : Pattern D) : a s < c s := (t s).2.property
  have sizes (s : Pattern D) := ht (Fintype.card (Other (a s) (c s)))
    (Fintype.card (W (i s))) ((Fintype.card_subtype_le _).trans (hd (i s)))
    ((dim (i s)).trans (dimension_card_le _))
  apply he (Ω := Sample D W) (C := Pattern D) le_rfl
    (fun s => W (i s)) (fun s => Other (a s) (c s)) (fun s => Rest D W (i s) (a s) (c s))
    (fun s => fixed D W (i s) (a s) (c s))
    (fun s => fixed_independent D W (i s) (a s) (c s))
    (fun s => splitPair D W (i s) (a s) (c s) (hac s))
    (fun s ω => low D W b s r (fun k => (ω k).val))
    (fun s z p => low D W b s r (vary D W (i s) (a s) (c s) z p.1 p.2))
  · intro s z p h
    rw [vary_split D W (i s) (a s) (c s) z (hac s) p] at h
    exact h
  · intro s z
    exact (slice_rank D W b hs diagonal s (i s) (a s) (c s) (hac s) (hmem s)
      z r L hl δ hδ.le (sizes s).1).le
  · exact fun s => (sizes s).2

/-- The simultaneous choice used immediately after the lemma in §7.2. -/
theorem exists_good (r : ℕ) :
    ∃ n : ℕ, ∀ (W : I → Type*) [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
      [∀ i, Fintype (W i)], (∀ i, n ≤ finrank F (W i)) →
      ∀ b : Output W, (∀ i A B, b i A B = b i B A) → (∀ i A, b i A A = (A i).val) →
      ∃ ω : Sample D W, ∀ s : Pattern D,
        r < rk (cut (combination D W b s (fun i => (ω i).val))
          (allowed D W (fun i => (ω i).val))) := by
  obtain ⟨n,hn⟩ := ramsey D r 1 zero_lt_one
  refine ⟨n, ?_⟩
  intro W _ _ _ dim b hs hd
  obtain ⟨hne,h⟩ := hn W dim b hs hd
  by_contra! hbad
  have hh (ω : Sample D W) : ∃ s : Pattern D, low D W b s r (fun i => (ω i).val) :=
    hbad ω
  simp [Box.density, Box.hit, hh] at h

end Nilsson.Obstruction
