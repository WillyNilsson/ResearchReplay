import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Card

/-!
# A metric on finite arrays of words

For each threshold t, at most b rows may fail to agree at precision b.
Two fully bounded rows agree automatically, and rows longer than the
threshold compare the counts of their t smallest entries. In between
those regimes agreement means literal equality.
-/
noncomputable section
open Set
namespace Layers

abbrev Word := List ℕ
abbrev ArrayOfWords := List Word

def row (x : ArrayOfWords) (i : ℕ) : Word := x.getD i []

def count (w : Word) (s : ℕ) : ℕ := w.countP (fun n ↦ decide (n ≤ s))

def token (x : ArrayOfWords) (i t s : ℕ) : ℕ :=
  min t (count (row x i) s)

structure Valid (x : ArrayOfWords) : Prop where
  high (i : ℕ) (hi : i < x.length) : ∀ a ∈ row x i, (row x i).length < a

def Vertex := {x : ArrayOfWords // Valid x}

instance : Countable Vertex := inferInstanceAs (Countable {x : ArrayOfWords // Valid x})

instance : Inhabited Vertex :=
  ⟨⟨[], ⟨fun _ h ↦ False.elim (Nat.not_lt_zero _ h)⟩⟩⟩

def Small (t : ℕ) (u : Word) : Prop := u.length ≤ t ∧ ∀ a ∈ u, a ≤ t

def Good (b t : ℕ) (u v : Word) : Prop :=
  u = v ∨ (Small t u ∧ Small t v) ∨
    (t < u.length ∧ t < v.length ∧ ∀ s,
      min t (count u s) ≤ min t (count v s) + b ∧ min t (count v s) ≤ min t (count u s) + b)

variable {u v w : Word} {b c t : ℕ}

theorem Good.symm (h : Good b t u v) : Good b t v u := by
  rcases h with rfl | ⟨hu,hv⟩ | ⟨hu,hv,h⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨hv,hu⟩)
  · exact Or.inr (Or.inr ⟨hv,hu,fun s ↦ (h s).symm⟩)

theorem Good.mono (h : Good b t u v) (hb : b ≤ c) : Good c t u v := by
  rcases h with rfl | hs | ⟨hu,hv,h⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hs)
  · refine Or.inr (Or.inr ⟨hu,hv,?_⟩)
    intro s
    have := h s
    omega

theorem Good.trans (h : Good b t u v) (g : Good c t v w) : Good (b+c) t u w := by
  rcases h with rfl | ⟨hu,hv⟩ | ⟨hu,hv,h⟩
  · exact g.mono (by omega)
  · rcases g with rfl | ⟨_,hw⟩ | ⟨hl,_⟩
    · exact Or.inr (Or.inl ⟨hu,hv⟩)
    · exact Or.inr (Or.inl ⟨hu,hw⟩)
    · exact (hl.not_ge hv.1).elim
  · rcases g with rfl | ⟨hs,_⟩ | ⟨_,hw,g⟩
    · exact Good.mono (b := b) (Or.inr (Or.inr ⟨hu,hv,h⟩)) (by omega)
    · exact (hv.not_ge hs.1).elim
    · refine Or.inr (Or.inr ⟨hu,hw,?_⟩)
      intro s
      have := h s
      have := g s
      omega

structure Fits (x y : ArrayOfWords) (b : ℕ) : Prop where
  zero : b = 0 → x = y
  diff : x.length ≠ y.length → x.length + y.length + 1 ≤ b
  rows : x.length = y.length → ∀ t, ∃ E : Finset ℕ, E.card ≤ b ∧
    ∀ i < x.length, i ∉ E → Good b t (row x i) (row y i)

variable {x y z : ArrayOfWords}

theorem fits_refl (x : ArrayOfWords) : Fits x x 0 :=
  ⟨fun _ ↦ rfl, fun h ↦ (h rfl).elim,fun _ _ ↦ ⟨∅,by simp,fun _ _ _ ↦ Or.inl rfl⟩⟩

theorem Fits.symm (h : Fits x y b) : Fits y x b := by
  refine ⟨fun e ↦ (h.zero e).symm, fun hne ↦ by
    rw [add_comm y.length]; exact h.diff (Ne.symm hne), ?_⟩
  intro he t
  obtain ⟨E,hE,hh⟩ := h.rows he.symm t
  exact ⟨E,hE,fun i hi hn ↦ (hh i (hi.trans_eq he) hn).symm⟩

theorem Fits.mono (h : Fits x y b) (hbc : b ≤ c) : Fits x y c := by
  refine ⟨fun e ↦ h.zero (by omega), fun hne ↦ (h.diff hne).trans hbc, ?_⟩
  intro he t
  obtain ⟨E,hE,hh⟩ := h.rows he t
  exact ⟨E,hE.trans hbc,fun i hi hn ↦ (hh i hi hn).mono hbc⟩

theorem Fits.level (h : Fits x y b) : x.length ≤ y.length + b := by
  by_cases e : x.length = y.length
  · omega
  · have := h.diff e; omega

theorem fits_big (h : 0 < b) (hx : x.length ≤ b) (_hy : y.length ≤ b)
    (hd : x.length ≠ y.length → x.length + y.length + 1 ≤ b) : Fits x y b := by
  refine ⟨fun e ↦ (h.ne' e).elim, hd, fun _ _ ↦
    ⟨Finset.range x.length, by simpa using hx, fun i hi hn ↦ (hn (Finset.mem_range.mpr hi)).elim⟩⟩

theorem Fits.trans (h : Fits x y b) (g : Fits y z c) : Fits x z (b+c) := by
  by_cases hxy : x.length = y.length
  · by_cases hyz : y.length = z.length
    · refine ⟨fun e ↦ (h.zero (by omega)).trans (g.zero (by omega)),
        fun hn ↦ (hn (hxy.trans hyz)).elim, ?_⟩
      intro _ t
      obtain ⟨E,hE,he⟩ := h.rows hxy t
      obtain ⟨F,hF,hf⟩ := g.rows hyz t
      refine ⟨E ∪ F,(Finset.card_union_le _ _).trans (Nat.add_le_add hE hF), ?_⟩
      intro i hi hn
      simp only [Finset.mem_union, not_or] at hn
      exact (he i hi hn.1).trans (hf i (hi.trans_eq hxy) hn.2)
    · have := g.diff hyz
      exact fits_big (by omega) (by omega) (by omega) (by omega)
  · have := h.diff hxy
    have := g.symm.level
    exact fits_big (by omega) (by omega) (by omega) (by omega)

theorem fits_some (x y : ArrayOfWords) : ∃ b, Fits x y b :=
  ⟨x.length + y.length + 1, fits_big (by omega) (by omega) (by omega) (fun _ ↦ le_rfl)⟩

open scoped Classical in
def gap (x y : ArrayOfWords) : ℕ := Nat.find (fits_some x y)

theorem fits_gap (x y : ArrayOfWords) : Fits x y (gap x y) := by
  classical
  exact Nat.find_spec (fits_some x y)

theorem gap_le : gap x y ≤ b ↔ Fits x y b := by
  classical
  exact ⟨(fits_gap x y).mono, fun hb ↦ Nat.find_min' (fits_some x y) hb⟩

@[simp] theorem gap_self (x : ArrayOfWords) : gap x x = 0 :=
  Nat.eq_zero_of_le_zero (gap_le.mpr (fits_refl x))

theorem gap_comm (x y : ArrayOfWords) : gap x y = gap y x :=
  le_antisymm (gap_le.mpr (fits_gap y x).symm) (gap_le.mpr (fits_gap x y).symm)

theorem gap_triangle (x y z : ArrayOfWords) : gap x z ≤ gap x y + gap y z :=
  gap_le.mpr ((fits_gap x y).trans (fits_gap y z))

theorem gap_same {k : ℕ} (hx : x.length = k) (hy : y.length = k) :
    gap x y ≤ k := by
  by_cases hk : k = 0
  · rw [hk] at hx hy ⊢
    simp [List.length_eq_zero_iff.mp hx, List.length_eq_zero_iff.mp hy]
  · exact gap_le.mpr (fits_big (by omega) hx.le hy.le (by omega))

instance : MetricSpace Vertex where
  dist a b := (gap a.val b.val : ℝ)
  dist_self a := by simp
  dist_comm a b := by rw [gap_comm]
  dist_triangle a b c := by exact_mod_cast gap_triangle a.val b.val c.val
  eq_of_dist_eq_zero {a b} h := Subtype.ext ((fits_gap a.val b.val).zero (by exact_mod_cast h))

theorem dist_eq (a b : Vertex) : dist a b = gap a.val b.val := rfl

end Layers
