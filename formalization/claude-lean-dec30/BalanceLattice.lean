import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# BalanceLattice

An abstract form of the canonical-minimum argument (Nilsson, §3):

* `S` : the stable elements of a lattice `α`, closed under binary `⊔` and `⊓`;
* `h : α → ℕ` : a strictly monotone height (stands in for total dimension);
* `d : α → ℤ` : a score, modular on `S`, bounded above by `M` on `S`,
  with `M` attained.

No finiteness of the ground field (or of `α`) is used: the strictly monotone
`ℕ`-valued height alone provides the minimal element.

The hypotheses "nonempty collection" and "least stable element" from the
task are not needed. Nonemptiness of `S` follows from attainment of `M`.
Attainment itself is assumed directly; the optional route via a bounded
height and a bounded integer score is not formalized.
-/

namespace BalanceLattice

variable {α : Type*} [Lattice α]

/-- The maximizers of the score `d` among stable elements, with maximum value `M`. -/
def Maximizers (S : Set α) (d : α → ℤ) (M : ℤ) : Set α :=
  {a | a ∈ S ∧ d a = M}

theorem mem_maximizers {S : Set α} {d : α → ℤ} {M : ℤ} {a : α} :
    a ∈ Maximizers S d M ↔ a ∈ S ∧ d a = M := Iff.rfl

/-- The maximizers form a sublattice: closed under `⊔` and `⊓`. -/
theorem maximizers_sup_inf (S : Set α) (d : α → ℤ) (M : ℤ)
    (hsup : ∀ a ∈ S, ∀ b ∈ S, a ⊔ b ∈ S)
    (hinf : ∀ a ∈ S, ∀ b ∈ S, a ⊓ b ∈ S)
    (hmod : ∀ a ∈ S, ∀ b ∈ S, d (a ⊔ b) + d (a ⊓ b) = d a + d b)
    (hbound : ∀ a ∈ S, d a ≤ M)
    {a b : α} (ha : a ∈ Maximizers S d M) (hb : b ∈ Maximizers S d M) :
    a ⊔ b ∈ Maximizers S d M ∧ a ⊓ b ∈ Maximizers S d M := by
  obtain ⟨haS, hda⟩ := mem_maximizers.1 ha
  obtain ⟨hbS, hdb⟩ := mem_maximizers.1 hb
  have h1 := hbound _ (hsup a haS b hbS)
  have h2 := hbound _ (hinf a haS b hbS)
  have h3 := hmod a haS b hbS
  exact ⟨mem_maximizers.2 ⟨hsup a haS b hbS, by linarith⟩,
    mem_maximizers.2 ⟨hinf a haS b hbS, by linarith⟩⟩

/-- Existence of a least maximizer, via a maximizer of minimal height. -/
theorem exists_least (S : Set α) (d : α → ℤ) (M : ℤ) (h : α → ℕ)
    (hh : StrictMono h)
    (hsup : ∀ a ∈ S, ∀ b ∈ S, a ⊔ b ∈ S)
    (hinf : ∀ a ∈ S, ∀ b ∈ S, a ⊓ b ∈ S)
    (hmod : ∀ a ∈ S, ∀ b ∈ S, d (a ⊔ b) + d (a ⊓ b) = d a + d b)
    (hbound : ∀ a ∈ S, d a ≤ M)
    (hatt : ∃ a ∈ S, d a = M) :
    ∃ w, IsLeast (Maximizers S d M) w := by
  classical
  have hex : ∃ n, ∃ a ∈ Maximizers S d M, h a = n := by
    obtain ⟨a, haS, hda⟩ := hatt
    exact ⟨h a, a, mem_maximizers.2 ⟨haS, hda⟩, rfl⟩
  obtain ⟨w, hw, hwn⟩ := Nat.find_spec hex
  refine ⟨w, hw, ?_⟩
  intro b hb
  have hm := (maximizers_sup_inf S d M hsup hinf hmod hbound hw hb).2
  by_contra hwb
  have hlt : w ⊓ b < w :=
    lt_of_le_of_ne inf_le_left (fun heq => hwb (inf_eq_left.mp heq))
  have hmin := Nat.find_min' hex ⟨w ⊓ b, hm, rfl⟩
  have hlt' := hh hlt
  omega

/-- The least maximizer exists and is unique. -/
theorem existsUnique_least (S : Set α) (d : α → ℤ) (M : ℤ) (h : α → ℕ)
    (hh : StrictMono h)
    (hsup : ∀ a ∈ S, ∀ b ∈ S, a ⊔ b ∈ S)
    (hinf : ∀ a ∈ S, ∀ b ∈ S, a ⊓ b ∈ S)
    (hmod : ∀ a ∈ S, ∀ b ∈ S, d (a ⊔ b) + d (a ⊓ b) = d a + d b)
    (hbound : ∀ a ∈ S, d a ≤ M)
    (hatt : ∃ a ∈ S, d a = M) :
    ∃! w, IsLeast (Maximizers S d M) w := by
  obtain ⟨w, hw⟩ := exists_least S d M h hh hsup hinf hmod hbound hatt
  exact ⟨w, hw, fun y hy => hy.unique hw⟩

/-- With an order-reversing involution `o` preserving stability and score:
`o w` is the greatest maximizer and `w ≤ o w` (isotropy). -/
theorem ortho_greatest (S : Set α) (d : α → ℤ) (M : ℤ) (o : α → α)
    (hinv : ∀ a, o (o a) = a)
    (hanti : ∀ a b, a ≤ b → o b ≤ o a)
    (hoS : ∀ a ∈ S, o a ∈ S)
    (hod : ∀ a ∈ S, d (o a) = d a)
    {w : α} (hw : IsLeast (Maximizers S d M) w) :
    IsGreatest (Maximizers S d M) (o w) ∧ w ≤ o w := by
  have hmo : ∀ a ∈ Maximizers S d M, o a ∈ Maximizers S d M := by
    intro a ha
    obtain ⟨haS, hda⟩ := mem_maximizers.1 ha
    exact mem_maximizers.2 ⟨hoS a haS, by rw [hod a haS, hda]⟩
  refine ⟨⟨hmo w hw.1, fun b hb => ?_⟩, hw.2 (hmo w hw.1)⟩
  have h1 : w ≤ o b := hw.2 (hmo b hb)
  have h2 := hanti _ _ h1
  rwa [hinv] at h2

/-- The least maximizer is fixed by every order automorphism preserving
the stable collection and the score. -/
theorem least_fixed (S : Set α) (d : α → ℤ) (M : ℤ) (φ : α ≃o α)
    (hφS : ∀ a, φ a ∈ S ↔ a ∈ S)
    (hφd : ∀ a ∈ S, d (φ a) = d a)
    {w : α} (hw : IsLeast (Maximizers S d M) w) :
    φ w = w := by
  obtain ⟨hS, hd⟩ := mem_maximizers.1 hw.1
  have h1 : φ w ∈ Maximizers S d M :=
    mem_maximizers.2 ⟨(hφS w).2 hS, by rw [hφd w hS, hd]⟩
  have hS' : φ.symm w ∈ S := (hφS _).1 (by rw [φ.apply_symm_apply]; exact hS)
  have h2 : φ.symm w ∈ Maximizers S d M := by
    refine mem_maximizers.2 ⟨hS', ?_⟩
    have := hφd (φ.symm w) hS'
    rw [φ.apply_symm_apply] at this
    rw [← this, hd]
  have h3 : w ≤ φ w := hw.2 h1
  have h4 : w ≤ φ.symm w := hw.2 h2
  have h5 : φ w ≤ w := by
    have := φ.monotone h4
    rwa [φ.apply_symm_apply] at this
  exact le_antisymm h5 h3

/-- Scope: the full canonical-minimum argument in the abstract setting.
The maximizers form a sublattice. There is a unique least maximizer `w`.
For an order-reversing involution preserving stability and score, `o w`
is the greatest maximizer and `w ≤ o w`. Finally `w` is fixed by every
order automorphism preserving the collection and the score. -/
theorem canonical_minimum (S : Set α) (d : α → ℤ) (M : ℤ) (h : α → ℕ)
    (hh : StrictMono h)
    (hsup : ∀ a ∈ S, ∀ b ∈ S, a ⊔ b ∈ S)
    (hinf : ∀ a ∈ S, ∀ b ∈ S, a ⊓ b ∈ S)
    (hmod : ∀ a ∈ S, ∀ b ∈ S, d (a ⊔ b) + d (a ⊓ b) = d a + d b)
    (hbound : ∀ a ∈ S, d a ≤ M)
    (hatt : ∃ a ∈ S, d a = M)
    (o : α → α)
    (hinv : ∀ a, o (o a) = a)
    (hanti : ∀ a b, a ≤ b → o b ≤ o a)
    (hoS : ∀ a ∈ S, o a ∈ S)
    (hod : ∀ a ∈ S, d (o a) = d a) :
    (∀ a ∈ Maximizers S d M, ∀ b ∈ Maximizers S d M,
        a ⊔ b ∈ Maximizers S d M ∧ a ⊓ b ∈ Maximizers S d M) ∧
    ∃! w, IsLeast (Maximizers S d M) w ∧
      IsGreatest (Maximizers S d M) (o w) ∧ w ≤ o w ∧
      ∀ φ : α ≃o α, (∀ a, φ a ∈ S ↔ a ∈ S) →
        (∀ a ∈ S, d (φ a) = d a) → φ w = w := by
  refine ⟨fun a ha b hb => maximizers_sup_inf S d M hsup hinf hmod hbound ha hb, ?_⟩
  obtain ⟨w, hw⟩ := exists_least S d M h hh hsup hinf hmod hbound hatt
  obtain ⟨hg, hiso⟩ := ortho_greatest S d M o hinv hanti hoS hod hw
  refine ⟨w, ⟨hw, hg, hiso, fun φ hφS hφd => least_fixed S d M φ hφS hφd hw⟩, ?_⟩
  intro y hy
  exact hy.1.unique hw

end BalanceLattice

#print axioms BalanceLattice.canonical_minimum
