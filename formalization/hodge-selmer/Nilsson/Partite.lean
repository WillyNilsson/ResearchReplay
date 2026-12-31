module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
import Mathlib.Combinatorics.Pigeonhole

/-!
# Partite selection for the isolated-index cancellations in Lemma 13

A single occurrence of a group can be varied freely among the chosen
indices. Other groups in the tuple may repeat. This requires only the
finite pigeonhole principle, by shrinking the groups in succession.
-/

public section
namespace Nilsson.Obstruction

private theorem monochromatic {A : Type*} [Fintype A] [Nonempty A] {n m : ℕ}
    (h : Fintype.card A * n ≤ m) (color : Fin m → A) :
    ∃ e : Fin n ↪ Fin m, ∀ i j, color (e i) = color (e j) := by
  classical
  obtain ⟨y, hy⟩ := Fintype.exists_le_card_fiber_of_mul_le_card color
    (by rw [Fintype.card_fin]; exact h : Fintype.card A * n ≤ Fintype.card (Fin m))
  let s := Finset.univ.filter (fun i => color i = y)
  obtain ⟨e⟩ : Nonempty (Fin n ↪ ↥s) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_coe]; exact hy)
  refine ⟨e.trans (Function.Embedding.subtype (· ∈ s)), ?_⟩
  have he (i : Fin n) : color (e i).val = y := (Finset.mem_filter.mp (e i).property).2
  exact fun i j => (he i).trans (he j).symm

/-- Select n indices in every group. The isolation property is imposed
for groups in S only. In the induction step enlarge the common block
size before homogenizing the next group, so that each other group has
a fixed n-element selection against which all its colors can be tested. -/
theorem partite_subset (G I C : Type*) [Fintype G] [Fintype I] [Fintype C] [Nonempty C]
    (S : Finset G) (n : ℕ) :
    ∃ L : ℕ, ∀ c : (I → Fin L) → C, ∃ f : G × Fin n ↪ Fin L,
      ∀ (g : I → G) (a b : I → Fin n) (k : I), g k ∈ S →
        (∀ j, j ≠ k → g j ≠ g k) → (∀ j, j ≠ k → a j = b j) →
        c (fun j => f (g j, a j)) = c (fun j => f (g j, b j)) := by
  classical
  induction S using Finset.induction_on generalizing n with
  | empty =>
    refine ⟨Fintype.card (G × Fin n), fun _ =>
      ⟨(Fintype.equivFin _).toEmbedding, ?_⟩⟩
    intro g a b k hk
    exact (Finset.notMem_empty _ hk).elim
  | @insert h S _ ih =>
    -- The profile of an index records the colors for all tuples of
    -- groups, positions in the other blocks, and choices of the isolated slot.
    let Profile := (I → G) → (I → Fin n) → I → C
    let m := Fintype.card Profile * n
    have hm : n ≤ m := Nat.le_mul_of_pos_left _ Fintype.card_pos
    let inc : Fin n ↪ Fin m := Fin.castLEEmb hm
    obtain ⟨L, hL⟩ := ih m
    refine ⟨L, ?_⟩
    intro c
    obtain ⟨F, hF⟩ := hL c
    let color : Fin m → Profile := fun t g a k =>
      c (fun j => F (g j, if j = k then t else inc (a j)))
    obtain ⟨e, he⟩ := monochromatic (n := n) (show Fintype.card Profile * n ≤ m from le_rfl) color
    let pick (r : G) : Fin n ↪ Fin m := if r = h then e else inc
    let embed : G × Fin n ↪ G × Fin m :=
      ⟨fun p => (p.1, pick p.1 p.2), by
        rintro ⟨r,i⟩ ⟨s,j⟩ hpair
        obtain ⟨rfl, hij⟩ := Prod.mk.inj hpair
        exact Prod.ext rfl ((pick _).injective hij)⟩
    refine ⟨embed.trans F, ?_⟩
    intro g a b k hk hiso hab
    change c (fun j => F (g j, pick (g j) (a j))) = c (fun j => F (g j, pick (g j) (b j)))
    rcases Finset.mem_insert.mp hk with hnew | hold
    · have eqn (t : I → Fin n) (ht : ∀ j, j ≠ k → a j = t j) :
          c (fun j => F (g j, pick (g j) (t j))) = color (e (t k)) g a k := by
        unfold color
        apply congrArg c
        funext j
        by_cases hj : j = k
        · subst j
          simp [pick, hnew]
        · have gh : g j ≠ h := hnew ▸ hiso j hj
          simp [pick, hj, gh, ht j hj]
      rw [eqn a (fun _ _ => rfl), eqn b hab, he (a k) (b k)]
    · exact hF g (fun j => pick (g j) (a j)) (fun j => pick (g j) (b j)) k hold hiso
        (fun j hj => congrArg (pick (g j)) (hab j hj))

/-- The six coefficient indices of T(E_ab,E_cd)_ij, with groups of five
chosen indices. The choice of L precedes the coloring. -/
theorem partite (G : Type*) [Fintype G] :
    ∃ L : ℕ, ∀ c : (Fin 6 → Fin L) → ZMod 2, ∃ f : G × Fin 5 ↪ Fin L,
      ∀ (g : Fin 6 → G) (a b : Fin 6 → Fin 5) (k : Fin 6),
        (∀ j, j ≠ k → g j ≠ g k) → (∀ j, j ≠ k → a j = b j) →
        c (fun j => f (g j, a j)) = c (fun j => f (g j, b j)) := by
  obtain ⟨L,hL⟩ := partite_subset G (Fin 6) (ZMod 2) Finset.univ 5
  refine ⟨L, fun c => ?_⟩
  obtain ⟨f,hf⟩ := hL c
  exact ⟨f, fun g a b k => hf g a b k (Finset.mem_univ _)⟩

end Nilsson.Obstruction
