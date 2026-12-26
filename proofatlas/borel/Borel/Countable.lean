import Borel.Saturation

/-!
# Keeping the motions countable

One cannot saturate an exceptional null set under the entire Euclidean
motion group. Instead include the original moves, the test family and the
grid shifts in a countable subfamily closed under products, inverses and
conjugation by each change of scale.
-/

open Set Function MeasureTheory

namespace BorelRepair
variable {X : Type*} [MeasurableSpace X] {H G : Motions X} {A B : Set X}

/-- Extract a countable motion system which retains a specified matching. -/
theorem OffNull.countable {μ : Measure X} (h : OffNull H μ A B)
    (seed : Set (X → X)) (small : seed.Countable)
    (permitted : ∀ f ∈ seed, H.allow f)
    (e : ℕ → X ≃ᵐ X)
    (hn : ∀ n f, H.allow f → H.allow (e n ∘ f ∘ (e n).symm)) :
    ∃ G : Motions X, Set.Countable {f | G.allow f} ∧
      (∀ f, G.allow f → H.allow f) ∧ (∀ f ∈ seed, G.allow f) ∧
      (∀ n f, G.allow f → G.allow (e n ∘ f ∘ (e n).symm)) ∧ OffNull G μ A B := by
  classical
  obtain ⟨U, V, mu, mv, nu, nv, I, hI, s, u, hu, ha, hb⟩ := h
  choose v hv hl hr using fun g : {f // H.allow f} => H.inv g.property
  let rev (f : X → X) := if hf : H.allow f then v ⟨f, hf⟩ else id
  let scale (n : ℕ) (f : X → X) := e n ∘ f ∘ (e n).symm
  let init := seed ∪ range u ∪ {id}
  let step (W : Set (X → X)) := W ∪ (rev '' W) ∪ image2 (· ∘ ·) W W ∪
    (⋃ n : ℕ, scale n '' W)
  let S : ℕ → Set (X → X) := Nat.rec (motive := fun _ => Set (X → X)) init
    (fun _ W => step W)
  have hc : ∀ n, (S n).Countable := by
    intro n
    induction n with
    | zero => exact (small.union (countable_range u)).union (countable_singleton id)
    | succ n ih =>
      exact ((ih.union (ih.image rev)).union (ih.image2 ih _)).union
        (countable_iUnion fun k => ih.image (scale k))
  have ok : ∀ n, ∀ f ∈ S n, H.allow f := by
    intro n
    induction n with
    | zero =>
      rintro f ((hf | ⟨i, rfl⟩) | rfl)
      · exact permitted f hf
      · exact hu i
      · exact H.ident
    | succ n ih =>
      rintro f (((hf | ⟨g, hg, rfl⟩) | ⟨g, hg, j, hj, rfl⟩) | hsc)
      · exact ih _ hf
      · simp only [rev, dif_pos (ih g hg)]
        exact hv _
      · exact H.mul (ih g hg) (ih j hj)
      · obtain ⟨k, g, hg, rfl⟩ := mem_iUnion.mp hsc
        exact hn _ _ (ih _ hg)
  let W := ⋃ n, S n
  have sub : init ⊆ W := subset_iUnion S 0
  have inc : Monotone S := monotone_nat_of_le_succ fun _ _ hf =>
    Or.inl (Or.inl (Or.inl hf))
  have valid : ∀ f ∈ W, H.allow f := by
    intro f hf
    obtain ⟨n, hn'⟩ := mem_iUnion.mp hf
    exact ok n f hn'
  have compose {f g} (hf : f ∈ W) (hg : g ∈ W) : f ∘ g ∈ W := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hf
    obtain ⟨j, hj⟩ := mem_iUnion.mp hg
    obtain ⟨k, hki, hkj⟩ := inc.directed_le i j
    exact mem_iUnion.mpr ⟨k+1, Or.inl (Or.inr ⟨f, hki hi, g, hkj hj, rfl⟩)⟩
  have inverse {f} (hf : f ∈ W) : ∃ g ∈ W, LeftInverse g f ∧ RightInverse g f := by
    obtain ⟨n, hnf⟩ := mem_iUnion.mp hf
    refine ⟨rev f, mem_iUnion.mpr ⟨n+1, Or.inl (Or.inl (Or.inr ⟨f, hnf, rfl⟩))⟩, ?_⟩
    simp only [rev, dif_pos (valid _ hf)]
    exact ⟨hl _, hr _⟩
  let G : Motions X := ⟨(· ∈ W), sub (.inr rfl), compose,
    fun hf => H.measurable (valid _ hf), inverse⟩
  refine ⟨G, countable_iUnion hc, valid, fun f hf => sub (.inl (.inl hf)), ?_,
    U, V, mu, mv, nu, nv, I, hI, s, u, fun i => sub (.inl (.inr ⟨i, rfl⟩)), ha, hb⟩
  intro n f hf
  obtain ⟨k, hk⟩ := mem_iUnion.mp (show f ∈ W from hf)
  exact mem_iUnion.mpr ⟨k+1, Or.inr (mem_iUnion.mpr ⟨n, f, hk, rfl⟩)⟩

theorem Equidecomp.mono (h : Equidecomp G A B) (inc : ∀ f, G.allow f → H.allow f) :
    Equidecomp H A B := by
  obtain ⟨I, hI, s, u, hu, ha, hb⟩ := h
  exact ⟨I, hI, s, u, fun i => inc _ (hu i), ha, hb⟩

end BorelRepair
#print axioms BorelRepair.OffNull.countable
