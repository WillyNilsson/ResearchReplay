import Layers.Distance
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Products of a free ultrafilter and simultaneous thinning

Any large set of d-tuples for the iterated product includes all increasing
d-tuples drawn from some infinite set. The recursive choice enforces
only finitely many conditions at each step.
-/
noncomputable section
open Set Filter
namespace Layers

def U : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)

theorem tailU (b : ℕ) : ∀ᶠ i in U, b < i :=
  (eventually_gt_atTop b).filter_mono (Ultrafilter.of_le _)

def power {α : Type} (F : Ultrafilter α) : ℕ → Ultrafilter (List α)
| 0 => pure []
| n+1 => F >>= fun i ↦ power F n >>= fun w ↦ pure (i::w)

abbrev tuples := power U

theorem at_zero {α : Type} {F : Ultrafilter α} {P : List α → Prop} :
    (∀ᶠ x in power F 0, P x) ↔ P [] := Iff.rfl

theorem at_succ {α : Type} {F : Ultrafilter α} {P : List α → Prop} {d : ℕ} :
    (∀ᶠ x in power F (d+1), P x) ↔ ∀ᶠ i in F, ∀ᶠ y in power F d, P (i::y) := Iff.rfl

theorem finite_words (d b : ℕ) :
    {w : Word | w.length ≤ d ∧ ∀ a ∈ w, a ≤ b}.Finite := by
  induction d with
  | zero =>
    apply (Set.finite_singleton ([] : Word)).subset
    rintro w ⟨hl, _⟩
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
  | succ d ih =>
    apply ((Set.finite_singleton ([] : Word)).union
      (Set.Finite.image2 List.cons (finite_Iic b) ih)).subset
    rintro (_|⟨a,w⟩) ⟨hl, hw⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨a, hw a (by simp), w, ⟨Nat.le_of_succ_le_succ hl,
        fun i h ↦ hw _ (List.mem_cons_of_mem _ h)⟩, rfl⟩

theorem eventually_fixed {α β : Type} {F : Ultrafilter α} {f : α → β} {A : Set β}
    (hA : A.Finite) (h : ∀ᶠ i in F, f i ∈ A) : ∃ a, ∀ᶠ i in F, f i = a := by
  letI : Fintype A := hA.fintype
  have hh : ∀ᶠ i in F, ∃ a : A, f i = a.val := h.mono (fun i hi ↦ ⟨⟨f i, hi⟩, rfl⟩)
  obtain ⟨a, ha⟩ := Ultrafilter.eventually_exists_iff.mp hh
  exact ⟨a.val, ha⟩

/-- A tuple of strictly increasing natural numbers. -/
def Increasing (w : Word) : Prop := w.Pairwise (· < ·)

def From (K : Set ℕ) (d : ℕ) (w : Word) : Prop :=
  w.length = d ∧ Increasing w ∧ ∀ a ∈ w, a ∈ K

variable {d : ℕ} {P : Word → Prop}

/-- A prefix can still be completed on a large set of tails. -/
def Live (d : ℕ) (P : Word → Prop) (w : Word) : Prop :=
  ∀ᶠ z in tuples (d - w.length), P (w ++ z)

theorem live_step {w : Word} (hl : w.length < d) (hp : Live d P w) :
    ∀ᶠ i in U, Live d P (w ++ [i]) := by
  unfold Live at *
  rw [show d - w.length = (d - (w.length+1)) + 1 by omega, at_succ] at hp
  simpa only [List.length_append, List.length_singleton, List.append_assoc,
    List.singleton_append] using hp

theorem live_extend (P : Word → Prop) (d b : ℕ) :
    ∃ i > b, ∀ w : Word, w.length < d → (∀ a ∈ w, a ≤ b) →
      Live d P w → Live d P (w ++ [i]) := by
  have h : ∀ᶠ i in U, ∀ w ∈ {w : Word | w.length ≤ d ∧ ∀ a ∈ w, a ≤ b},
      w.length < d → Live d P w → Live d P (w ++ [i]) := by
    refine (eventually_all_finite (finite_words d b)).mpr fun w _ ↦ ?_
    by_cases hw : w.length < d ∧ Live d P w
    · exact (live_step hw.1 hw.2).mono fun _ hi _ _ ↦ hi
    · exact Eventually.of_forall fun _ h1 h2 ↦ (hw ⟨h1,h2⟩).elim
  obtain ⟨i, hi, hh⟩ := ((tailU b).and h).exists
  exact ⟨i, hi, fun w hl hb ↦ hh w ⟨hl.le, hb⟩ hl⟩

theorem fusion (hp : ∀ᶠ w in tuples d, P w) :
    ∃ K : Set ℕ, K.Infinite ∧ ∀ w, From K d w → P w := by
  choose g hg he using live_extend P d
  let a : ℕ → ℕ := Nat.rec 0 (fun _ x ↦ g x)
  have ha : StrictMono a := strictMono_nat_of_lt_succ fun i ↦ hg (a i)
  let K := Set.range (fun n ↦ a (n+1))
  have hk : K.Infinite := infinite_range_of_injective
    (show StrictMono (fun n ↦ a (n+1)) from fun _ _ h ↦ ha (Nat.succ_lt_succ h)).injective
  have H (w : Word) (hl : w.length ≤ d) (hi : Increasing w) (hm : ∀ j ∈ w, j ∈ K) :
      Live d P w := by
    induction w using List.reverseRec with
    | nil => exact hp
    | append_singleton w b ih =>
      simp only [List.length_append, List.length_singleton] at hl
      obtain ⟨hb, _, hlt⟩ := List.pairwise_append.mp hi
      obtain ⟨n, rfl⟩ := hm b (by simp)
      apply he (a n) w (by omega)
      · intro j hj
        have hle : j < a (n+1) := hlt j hj _ (by simp)
        obtain ⟨m, rfl⟩ := hm j (List.mem_append_left _ hj)
        have hmn : m+1 < n+1 := ha.lt_iff_lt.mp hle
        exact ha.monotone (Nat.le_of_lt_succ hmn)
      · exact ih (by omega) hb (fun _ hj ↦ hm _ (List.mem_append_left _ hj))
  refine ⟨K, hk, fun w hw ↦ ?_⟩
  have ht := H w hw.1.le hw.2.1 hw.2.2
  unfold Live at ht
  rw [hw.1, Nat.sub_self, at_zero, List.append_nil] at ht
  exact ht

end Layers
