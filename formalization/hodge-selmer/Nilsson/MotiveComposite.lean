module

public import Nilsson.MotiveModulo

/-! Any product of the uniform Kimura length, with different factors
permitted, factors through a twist when every factor kills the low rows. -/
@[expose] public section
noncomputable section
namespace Nilsson.Motive
open CategoryTheory

variable {C D R : Type*} [Category C] [Category D] [Category R]
    [Preadditive C] [Preadditive D] [Preadditive R]
    (H : C ⥤ D) [H.Additive] (Q : D ⥤ R) {U : C → Prop} {M : C}

/-- An exponent for the entire ideal of homologically trivial maps. -/
def Bound (M : C) (k : ℕ) : Prop :=
  ∀ l : List (End M), l.length = k → (∀ f ∈ l, action H M f = 0) → l.prod = 0

theorem Bound.nil {k : ℕ} (bound : Bound H M k) : NilKernel H M := by
  intro f hf
  have he := bound (List.replicate k f) (List.length_replicate ..)
    (fun g hg => (List.eq_of_mem_replicate hg).symm ▸ hf)
  exact ⟨k,by simpa only [List.prod_replicate] using he⟩

/-- Conditions pertaining to the realization of one cutoff. -/
structure Cut (H : C ⥤ D) (Q : D ⥤ R) (U : C → Prop) : Prop where
  sums : Sums U
  realize : Realizes H Q U
  kill : Kills H Q U
  images : ∀ {M N : C} (f : M ⟶ N), Nonempty (Image (H.map f))

variable {H Q} [H.Full]

theorem Cut.replace (T : Cut H Q U) (x : End M) (h : RowsZero H Q x.asHom) :
    ∃ n : End M, action H M n = 0 ∧ Mod U x.asHom n.asHom := by
  obtain ⟨I⟩ := T.images x.asHom
  obtain ⟨g,n,hg,hn,he⟩ := (ideals H Q U T.realize T.kill _ I).mp h
  refine ⟨.of n,End.ext hn,?_⟩
  change Through U (x.asHom - n)
  rw [← he,add_sub_cancel_right]
  exact hg

theorem Cut.list (T : Cut H Q U) (l : List (End M)) (h : ∀ x ∈ l, RowsZero H Q x.asHom) :
    ∃ n : List (End M), n.length = l.length ∧ (∀ f ∈ n, action H M f = 0) ∧
      Mod U l.prod.asHom n.prod.asHom := by
  induction l with
  | nil => exact ⟨[],rfl,by simp,Mod.refl T.sums _⟩
  | cons x l ih =>
    obtain ⟨a,ha,hx⟩ := T.replace x (h _ (List.mem_cons_self ..))
    obtain ⟨n,hl,hn,he⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨a::n,by simp [hl],?_,?_⟩
    · intro f hf
      rcases List.mem_cons.mp hf with rfl|e
      · exact ha
      exact hn _ e
    rw [List.prod_cons,List.prod_cons,End.mul_asHom,End.mul_asHom]
    exact Mod.comp T.sums he hx

theorem Cut.power {k : ℕ} (T : Cut H Q U) (bound : Bound H M k)
    (l : List (End M)) (hl : l.length = k) (h : ∀ x ∈ l, RowsZero H Q x.asHom) :
    Through U l.prod.asHom := by
  obtain ⟨n,hn,he,hg⟩ := T.list l h
  rw [bound n (hn.trans hl) he] at hg
  exact Mod.zero_iff.mp hg

/-- The same exponent works simultaneously at all cutoffs. -/
theorem uniform {L : ℕ → C} {k : ℕ} (bound : Bound H M k)
    (Q : ℕ → D ⥤ R) (U : ℕ → C → Prop) (T : ∀ r, Cut H (Q r) (U r))
    (neg : ∀ r, Negative (U r) L r) :
    ∀ r, ∀ l : List (End M), l.length = k → (∀ f ∈ l, RowsZero H (Q r) f.asHom) →
      Vanishes L r l.prod.asHom :=
  fun r l hl h => through_vanishes _ (neg r) ((T r).power bound l hl h)

end Nilsson.Motive
