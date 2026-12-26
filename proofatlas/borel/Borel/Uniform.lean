import Borel.Combine
import Mathlib.Data.Fintype.Prod

/-! Uniformity over invariant null sets, and parallel labelled compression. -/
open Set Function MeasureTheory
namespace Slots
variable {X : Type*} {I J K L : Type}
variable [MeasurableSpace X] {A : Set X} {M N P : (X → X) → Prop}

private lemma selector_test [Fintype L] {s : X → L}
    (hs : ∀ l, MeasurableSet {x | s x = l}) (P : L → X → Prop)
    (hP : ∀ l, MeasurableSet {x | P l x}) :
    MeasurableSet {x | P (s x) x} := by
  have eq : {x | P (s x) x} = ⋃ l : L, {x | s x = l} ∩ {x | P l x} := by
    ext x
    simp
  rw [eq]
  exact MeasurableSet.iUnion fun l => (hs l).inter (hP l)

/-- Composition keeps the list of available moves finite. -/
theorem Reduces.chain [Fintype J] [Fintype K] (h : Reduces A M I J)
    (h' : Reduces A N J K) (mcomp : ∀ {f g}, N f → M g → P (f ∘ g)) :
    Reduces A P I K := by
  obtain ⟨L, _, u, r, hu, mu, hr, tr, ir⟩ := h
  obtain ⟨N, _, v, s, hv, mv, hs, ts, is'⟩ := h'
  let w := fun p : L × N => v p.2 ∘ u p.1
  let t := fun a x =>
    let p := r a x
    let q := s p.1 (u p.2 x)
    (q.1, p.2, q.2)
  refine ⟨L × N, inferInstance, w, t, fun p => mcomp (hv _) (hu _),
    fun p => (mv _).comp (mu _), ?_, ts.comp tr, is'.comp ir tr⟩
  intro a k
  apply selector_test (hr a) (fun p x =>
    let q := s p.1 (u p.2 x)
    (q.1, p.2, q.2) = k)
  intro p
  apply selector_test (s := fun x => s p.1 (u p.2 x))
    (fun q => (hs p.1 q).preimage (mu p.2)) (fun q _ => (q.1, p.2, q.2) = k)
  intro q
  by_cases hq : (q.1, p.2, q.2) = k <;> simp [hq]

/-- Two batches run the same selector, with disjoint label ranges. -/
theorem Reduces.batch {m n d : ℕ} (h : Reduces A M (Fin n) (Fin d))
    (le : m ≤ n * 2) : Reduces A M (Fin m) (Fin (d * 2)) := by
  obtain ⟨e⟩ : Nonempty (Fin m ↪ Fin n × Fin 2) :=
    Embedding.nonempty_of_card_le (by simpa using le)
  obtain ⟨f⟩ : Nonempty (Fin d × Fin 2 ↪ Fin (d * 2)) :=
    Embedding.nonempty_of_card_le (by simp)
  obtain ⟨L, _, u, r, hu, mu, hr, tr, ir⟩ := h
  let t (a : Fin m) (x : X) :=
    (f ((r (e a).1 x).1, (e a).2), (r (e a).1 x).2)
  refine ⟨L, inferInstance, u, t, hu, mu, ?_, ?_, ?_⟩
  · intro a k
    apply selector_test (hr (e a).1) (fun p _ => (f (p.1, (e a).2), p.2) = k)
    intro l
    by_cases h : (f (l.1, (e a).2), l.2) = k <;> simp [h]
  · rintro ⟨a, x⟩ hx
    exact ⟨mem_univ _, (tr (x := ((e a).1, x)) ⟨mem_univ _, hx.2⟩).2⟩
  · rintro ⟨a, x⟩ hx ⟨b, y⟩ hy eq
    have ep := Prod.mk.inj eq
    have es := Prod.mk.inj (f.injective ep.1)
    have ei : ((e a).1, x) = ((e b).1, y) :=
      ir ⟨mem_univ _, hx.2⟩ ⟨mem_univ _, hy.2⟩ (Prod.ext es.1 ep.2)
    exact Prod.ext (e.injective (Prod.ext (Prod.mk.inj ei).1 es.2)) (Prod.mk.inj ei).2

end Slots

namespace BorelRepair
open Slots
variable {X K : Type*} [MeasurableSpace X] {G : Motions X}
  {Q : Set X} {Bdd : Set X → Prop}

def Priced (G : Motions X) (w : (X → X) → ℕ) (k : ℕ) (f : X → X) :=
  G.allow f ∧ w f ≤ k

def Exceptional (G : Motions X) (μ : Measure X) (Y : Set X) :=
  MeasurableSet Y ∧ μ Y = 0 ∧ ∀ g, G.allow g → ∀ x, g x ∈ Y ↔ x ∈ Y

/-- Countable union turns an a priori set-dependent reduction into one with
uniformly many target labels and uniformly bounded cost. -/
theorem Grid.uniformDouble (μ : Measure X) (T : Grid G ∅ Q Bdd K)
    (charge : ∀ Y : Set X, MeasurableSet Y → μ Y = 0 → NoConcentration G Y Q Bdd)
    (w : (X → X) → ℕ) :
    ∃ d C : ℕ, 0 < d ∧ ∀ Y, Exceptional G μ Y →
      Reduces (Y ∩ Q) (Priced G w C) (Fin (d * 2)) (Fin d) := by
  classical
  by_contra! h
  have bad (p : ℕ × ℕ) : ∃ Y, Exceptional G μ Y ∧
      ¬ Reduces (Y ∩ Q) (Priced G w p.2) (Fin ((p.1+1)*2)) (Fin (p.1+1)) :=
    h (p.1+1) p.2 (Nat.succ_pos _)
  choose Y hy fail using bad
  let Z := ⋃ p, Y p
  have mz : MeasurableSet Z := MeasurableSet.iUnion fun p => (hy p).1
  have nz : μ Z = 0 := measure_iUnion_null fun p => (hy p).2.1
  have stable (g) (hg : G.allow g) (x) : g x ∈ Z ↔ x ∈ Z := by
    simp only [Z, mem_iUnion]
    exact exists_congr fun p => (hy p).2.2 g hg x
  let U : Grid G Z Q Bdd K := { T with hY := mz, stable := fun hg => stable _ hg }
  by_cases ne : Z.Nonempty
  · obtain ⟨d, red⟩ := U.uniform (charge Z mz nz) ne
    obtain ⟨x, hx⟩ := ne
    obtain ⟨i, y, hq, rfl⟩ := U.covers x
    have iy : y ∈ Z ∩ Q := ⟨(U.stable (U.allow i) y).mp hx, hq⟩
    cases d with
    | zero =>
      obtain ⟨L, _, u, r, _⟩ := red 1
      exact Fin.elim0 (r 0 y).1
    | succ d =>
      obtain ⟨L, _, u, r, hu, mu, hr, tr, ir⟩ := red ((d+1)*2)
      obtain ⟨C, hc⟩ := (Set.finite_range fun l => w (u l)).bddAbove
      let p := (d, C)
      have sub : univ (α := Fin ((d+1)*2)) ×ˢ (Y p ∩ Q) ⊆
          univ ×ˢ (Z ∩ Q) :=
        Set.prod_mono (Subset.refl _) (inter_subset_inter_left Q (subset_iUnion Y p))
      apply fail p
      refine ⟨L, inferInstance, u, r, fun l => ⟨hu l, hc ⟨l, rfl⟩⟩, mu, hr, ?_, ir.mono sub⟩
      rintro ⟨a, z⟩ hz
      exact ⟨mem_univ _, ((hy p).2.2 _ (hu (r a z).2) z).mpr hz.2.1, (tr (sub hz)).2.2⟩
  · have ye : Y (0, w id) = ∅ := Set.eq_empty_of_forall_notMem
      fun x hx => ne ⟨x, mem_iUnion.mpr ⟨_, hx⟩⟩
    apply fail (0, w id)
    refine ⟨Unit, inferInstance, fun _ => id, fun _ _ => (0, ()),
      fun _ => ⟨G.ident, le_rfl⟩, fun _ => measurable_id, ?_, ?_, ?_⟩
    · intro a k
      by_cases eq : (0, ()) = k <;> simp [eq]
    · simp [ye, Set.MapsTo]
    · simp [ye, Set.InjOn]

theorem Grid.logarithmic (μ : Measure X) (T : Grid G ∅ Q Bdd K)
    (charge : ∀ Y : Set X, MeasurableSet Y → μ Y = 0 → NoConcentration G Y Q Bdd)
    (w : (X → X) → ℕ) (hi : w id = 0)
    (hm : ∀ {g f}, G.allow g → G.allow f → w (g ∘ f) ≤ w g + w f) :
    ∃ d C : ℕ, 0 < d ∧ ∀ Y, Exceptional G μ Y → ∀ j m : ℕ, m ≤ d * 2^j →
      Reduces (Y ∩ Q) (Priced G w (C*j)) (Fin m) (Fin d) := by
  obtain ⟨d, C, hd, hx⟩ := T.uniformDouble μ charge w
  refine ⟨d, C, hd, ?_⟩
  intro Y hy j
  induction j with
  | zero =>
    intro m le
    simp only [pow_zero, mul_one] at le
    refine ⟨Unit, inferInstance, fun _ => id, fun a _ => (Fin.castLE le a, ()),
      fun _ => ⟨G.ident, by simp [hi]⟩, fun _ => measurable_id, ?_, ?_, ?_⟩
    · intro a k
      by_cases h : (Fin.castLE le a, ()) = k <;> simp [h]
    · exact fun _ hp => ⟨mem_univ _, hp.2⟩
    · rintro ⟨a, x⟩ _ ⟨b, y⟩ _ e
      change (Fin.castLE le a, x) = (Fin.castLE le b, y) at e
      exact Prod.ext (Fin.ext (congrArg (@Fin.val d) (Prod.mk.inj e).1)) (Prod.mk.inj e).2
  | succ j ih =>
    intro m le
    rw [pow_succ, ← mul_assoc] at le
    apply ((ih _ le_rfl).batch le).chain (hx Y hy)
    intro g f hg hf
    exact ⟨G.mul hg.1 hf.1, (hm hg.1 hf.1).trans
      ((Nat.add_le_add hg.2 hf.2).trans (by rw [Nat.mul_succ, Nat.add_comm]))⟩
end BorelRepair

#print axioms BorelRepair.Grid.logarithmic
