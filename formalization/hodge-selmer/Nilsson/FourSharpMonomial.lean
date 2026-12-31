module

public import Nilsson.FourSharpLattice

/-!
# Integral generation by split determinant monomials

The constructors model tensor product, insertion of neutral pairs
and contraction of dual lines. A split input specifies nonnegative
multiplicities at τ and the exact number of padding planes.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp.Lattice.Data

open Finset

variable {I J : Type*} [Fintype I] (A : Data I J)

inductive Build : Counts I → Prop
  | start (j : J) (a : Counts I) (fixed : ∀ σ τ, A.same j σ τ → a σ = a τ)
      (k : ℕ) (pad : A.d * size a + 2*k = A.rank j) : Build a
  | pair (b : I → ℕ) : Build (neutral b)
  | prod {a b : Counts I} (ha : Build a) (hb : Build b) : Build (a+b)
  | contract {a : Counts I} (b : I → ℕ) (h : Build (a + neutral b)) : Build a

variable {A}

theorem lower {a : Counts I} (h : A.Build a) : charge a ∈ A.Y := by
  induction h with
  | start j a fixed k pad => exact A.mem (A.count fixed (by omega))
  | pair b =>
    have he : charge (neutral b) = 0 := by ext i; simp [neutral,charge]
    rw [he]
    exact A.Y.zero_mem
  | prod _ _ ha hb => rw [charge_add]; exact A.Y.add_mem ha hb
  | contract b _ ha => rwa [charge_neutral] at ha

theorem pad {s t : ℕ} (hs : Even s) (ht : Even t) (h : s ≤ t) :
    ∃ k, s + 2*k = t := by
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,hj⟩ := ht
  exact ⟨j-i,by omega⟩

theorem monomial (hd : Even A.d) (hs : ∀ j, Even (A.rank j))
    {m : X I} {j : J} (h : A.Allowed j m) : A.Build (positive m) := by
  have he : A.d * size (positive m) ≤ A.rank j := by rw [size_positive]; exact h.2
  obtain ⟨k,hk⟩ := pad (hd.mul_right _) (hs j) he
  exact .start j _ (fun σ τ e => congrArg Int.toNat (h.1 σ τ e)) k hk

theorem combine {m n : X I} (hm : A.Build (positive m)) (hn : A.Build (positive n)) :
    A.Build (positive (m+n)) := by
  obtain ⟨b,hb⟩ := collect m n
  exact .contract b (hb ▸ Build.prod hm hn)

theorem upper (hd : Even A.d) (hs : ∀ j, Even (A.rank j))
    {m : X I} (h : m ∈ A.Y) : A.Build (positive m) := by
  let S : AddSubgroup (X I) := {
    carrier := {m | A.Build (positive m) ∧ A.Build (positive (-m))}
    add_mem' := by
      intro m n hm hn
      refine ⟨combine hm.1 hn.1,?_⟩
      rw [neg_add]
      exact combine hm.2 hn.2
    neg_mem' := by
      intro m hm
      exact ⟨hm.2,by rw [neg_neg]; exact hm.1⟩
    zero_mem' := by
      have he : positive (0 : X I) = neutral 0 := by
        funext σ
        simp [positive,signed,neutral]
      rw [Set.mem_ofPred,neg_zero,he]
      exact ⟨.pair _,.pair _⟩ }
  have le : A.Y ≤ S := by
    apply (AddSubgroup.closure_le _).mpr
    rintro n ⟨j,hj⟩
    exact ⟨monomial hd hs hj,monomial hd hs (A.neg hj)⟩
  exact (le h).1

theorem build_iff (hd : Even A.d) (hs : ∀ j, Even (A.rank j)) (a : Counts I) :
    A.Build a ↔ charge a ∈ A.Y := by
  refine ⟨lower,?_⟩
  intro h
  obtain ⟨b,hb⟩ := canonical a
  exact hb.symm ▸ Build.prod (upper hd hs h) (.pair b)

theorem lattice (hd : Even A.d) (hs : ∀ j, Even (A.rank j)) :
    (∀ i, A.Build (positive (basis i))) ↔ A.Y = ⊤ := by
  constructor
  · intro h
    apply generate
    intro i
    simpa only [charge_positive] using lower (h i)
  intro h i
  exact upper hd hs (by rw [h]; trivial)

end Nilsson.FourSharp.Lattice.Data

#print axioms Nilsson.FourSharp.Lattice.Data.monomial
#print axioms Nilsson.FourSharp.Lattice.Data.combine
#print axioms Nilsson.FourSharp.Lattice.Data.build_iff
#print axioms Nilsson.FourSharp.Lattice.Data.lattice
