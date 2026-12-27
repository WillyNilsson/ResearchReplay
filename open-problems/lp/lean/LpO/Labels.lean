import LpO.Basic

/-!
# Ordered sampling of labels
Only the first d entries of an assignment are used. Pulling back an
event to any increasing list of slots preserves its iterated largeness.
-/
open Set Filter
namespace LpO

abbrev Labels := ℕ → ℕ
abbrev put (u : Labels) (d i : ℕ) := Function.update u d i

def Many : ℕ → (Labels → Prop) → Prop
| 0, P => P (fun _ ↦ 0)
| d+1, P => Many d (fun u ↦ ∀ᶠ i in U, P (put u d i))

def Before {Y : Type*} (d : ℕ) (f : Labels → Y) : Prop :=
  ∀ u v, (∀ j, j < d → u j = v j) → f u = f v

def Slots (d D : ℕ) (h : ℕ → ℕ) : Prop :=
  (∀ i, i < d → h i < D) ∧ ∀ i j, i < j → j < d → h i < h j

namespace Many

variable {d D : ℕ} {P Q : Labels → Prop}

theorem all (h : ∀ u, P u) : Many d P := by
  induction d generalizing P with
  | zero => exact h _
  | succ d ih =>
    rw [Many]
    exact ih fun u ↦ Eventually.of_forall fun i ↦ h _

theorem mono (h : Many d P) (h' : ∀ u, P u → Q u) : Many d Q := by
  induction d generalizing P Q with
  | zero => exact h' _ h
  | succ d ih =>
    rw [Many] at h ⊢
    exact ih h fun _ he ↦ he.mono fun _ hp ↦ h' _ hp

theorem and (h : Many d P) (h' : Many d Q) : Many d fun u ↦ P u ∧ Q u := by
  induction d generalizing P Q with
  | zero => exact ⟨h,h'⟩
  | succ d ih =>
    rw [Many] at h h' ⊢
    exact (ih h h').mono fun _ he ↦ he.1.and he.2

theorem witness (h : Many d P) : ∃ u, P u := by
  induction d generalizing P with
  | zero => exact ⟨_,h⟩
  | succ d ih =>
    rw [Many] at h
    obtain ⟨u,hu⟩ := ih h
    obtain ⟨i,hi⟩ := hu.exists
    exact ⟨_,hi⟩

theorem every {I : Type*} [Fintype I] (R : Labels → I → Prop)
    (h : ∀ i, Many d fun u ↦ R u i) : Many d fun u ↦ ∀ i, R u i := by
  classical
  have hh (s : Finset I) : Many d fun u ↦ ∀ i ∈ s, R u i := by
    induction s using Finset.induction_on with
    | empty => exact all fun _ _ he ↦ by simp at he
    | @insert i t _ ih =>
      exact ((h i).and ih).mono fun u hu ↦ (Finset.forall_mem_insert _ _ _).mpr hu
  exact (hh Finset.univ).mono fun _ hu i ↦ hu i (Finset.mem_univ _)

theorem increasing (d : ℕ) : Many d fun u ↦ ∀ i j, i < j → j < d → u i < u j := by
  induction d with
  | zero => exact all (by intros; omega)
  | succ d ih =>
    rw [Many]
    apply ih.mono
    intro u hu
    have hh : ∀ᶠ n in U, ∀ i : Fin d, u i < n :=
      (eventually_all.mpr fun i ↦ (eventually_gt_atTop (u i)).filter_mono tailU)
    filter_upwards [hh] with n hn
    intro i j hij hj
    by_cases h : j = d
    · subst j
      simpa [put,hij.ne] using hn ⟨i,hij⟩
    · have h₀ : j < d := by omega
      simpa [put,(hij.trans h₀).ne,h] using hu i j hij h₀

theorem slots (h : ℕ → ℕ) (hs : Slots d D h) (hb : Before d P)
    (hp : Many d P) : Many D fun u ↦ P (u ∘ h) := by
  induction D generalizing d P with
  | zero =>
    have hd : d = 0 := by
      by_contra hn
      exact Nat.not_lt_zero _ (hs.1 0 (Nat.pos_of_ne_zero hn))
    subst d
    exact hp
  | succ D ih =>
    rw [Many]
    by_cases he : ∀ i, i < d → h i < D
    · apply (ih (d := d) ⟨he,hs.2⟩ hb hp).mono
      intro u hu
      refine Eventually.of_forall fun j ↦ ?_
      rw [hb _ (u ∘ h) ?_]
      · exact hu
      · intro i hi
        simp [put,(he i hi).ne]
    push Not at he
    obtain ⟨i,hi,hle⟩ := he
    have hi' := hs.1 i hi
    have hlast : d = i+1 := by
      by_contra hn
      have hh := hs.2 i (i+1) (by omega) (by omega)
      have := hs.1 (i+1) (by omega)
      omega
    subst d
    rw [Many] at hp
    have hs' : Slots i D h := by
      refine ⟨fun j hj ↦ ?_,fun j k hjk hk ↦ hs.2 j k hjk (by omega)⟩
      have := hs.2 j i hj hi
      omega
    have hb' : Before i (fun u ↦ ∀ᶠ n in U, P (put u i n)) := by
      intro u v huv
      apply congrArg (fun Q : ℕ → Prop ↦ ∀ᶠ n in U, Q n)
      funext n
      apply hb
      intro j hj
      by_cases hji : j = i
      · subst j; simp [put]
      · simp [put,hji,huv j (by omega)]
    apply (ih hs' hb' hp).mono
    intro u hu
    filter_upwards [hu] with n hn
    rw [hb _ (put (u ∘ h) i n) ?_]
    · exact hn
    · intro j hj
      by_cases hji : j = i
      · subst j; rw [Function.comp_apply, show h i = D by omega]; simp [put]
      · simp [put,hji,(hs'.1 j (by omega)).ne]

end Many
end LpO
