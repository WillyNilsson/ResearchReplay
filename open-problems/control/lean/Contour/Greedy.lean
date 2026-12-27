import Contour.Basic
import Mathlib.SetTheory.Cardinal.Order

/-!
# Exponential upper bound

Greedy coloring in a well-order gives singleton components with any
number of colors strictly larger than the ball cardinality.
-/

noncomputable section
open Classical
open scoped Pointwise

namespace Contour
variable {G : Type} [Group G] {T W : G}

private def letters (T W : G) : Finset G := {T,T⁻¹,W,W⁻¹}

private theorem remove_letter {r : ℕ} {x : G} (hx : x ∈ ball T W r) (hn : x ≠ 1) :
    x ∈ ball T W (r-1) * letters T W := by
  induction r with
  | zero => simp [hn] at hx
  | succ r ih =>
    rw [ball_add,ball_one] at hx
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.mem_mul.mp hx
    rw [Nat.add_sub_cancel]
    rcases (Finset.mem_insert.mp hb) with hb|hb
    · rw [hb,mul_one] at hab
      rw [hab] at ha
      obtain ⟨u,hu,v,hv,he⟩ := Finset.mem_mul.mp (ih ha)
      exact Finset.mem_mul.mpr ⟨u,enlarge (by omega) hu,v,hv,he⟩
    exact Finset.mem_mul.mpr ⟨a,ha,b,hb,hab⟩

theorem ball_upper (T W : G) (r : ℕ) : (ball T W r).card < 4^(r+1) := by
  have ha : (letters T W).card ≤ 4 := by
    unfold letters
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    simp
  induction r with
  | zero => simp
  | succ r ih =>
    have h : ball T W (r+1) ⊆ insert 1 (ball T W r * letters T W) := by
      intro x hx
      by_cases hn : x = 1
      · exact Finset.mem_insert.mpr (Or.inl hn)
      exact Finset.mem_insert.mpr (Or.inr (remove_letter hx hn))
    have hh := (Finset.card_le_card h).trans (Finset.card_insert_le _ _)
    have hm : (ball T W r * letters T W).card ≤ (ball T W r).card * 4 :=
      Finset.card_mul_le.trans (Nat.mul_le_mul_left _ ha)
    rw [pow_succ 4 (r+1)]
    omega

private theorem next_color {q r : ℕ} (h : (ball T W r).card < q) (x : G)
    (f : ∀ y, WellOrderingRel y x → Fin q) :
    ∃ c : Fin q, ∀ y, ∀ h' : WellOrderingRel y x, x⁻¹*y ∈ ball T W r → c ≠ f y h' := by
  let used (a : G) := if h' : WellOrderingRel (x*a) x then f _ h' else (⟨0,by omega⟩ : Fin q)
  have hc : ((ball T W r).image used).card < (Finset.univ : Finset (Fin q)).card := by
    simpa using Finset.card_image_le.trans_lt h
  obtain ⟨c,_,hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  refine ⟨c,fun y h' hy he ↦ hc ?_⟩
  refine Finset.mem_image.mpr ⟨x⁻¹*y,hy,?_⟩
  simp [used,h',he]

theorem greedy {q r : ℕ} (h : (ball T W r).card < q) (D : ℕ) :
    Colors T W q r D := by
  let wf : WellFounded (WellOrderingRel (α := G)) := IsWellFounded.wf
  let F (x : G) (f : ∀ y, WellOrderingRel y x → Fin q) := (next_color h x f).choose
  let c : G → Fin q := wf.fix (C := fun _ ↦ Fin q) F
  have diff (x y : G) (hlt : WellOrderingRel y x) (hb : x⁻¹*y ∈ ball T W r) :
      c x ≠ c y := by
    have he : c x = F x (fun y _ ↦ c y) := WellFounded.fix_eq _ _ _
    rw [he]
    exact (next_color h x (fun y _ ↦ c y)).choose_spec y hlt hb
  have same {x y : G} (he : c x = c y) (hb : x⁻¹*y ∈ ball T W r) : x = y := by
    rcases trichotomous (r := WellOrderingRel) x y with hlt|heq|hlt
    · exact False.elim (diff y x hlt (mem_distance_symm hb) he.symm)
    · exact heq
    exact False.elim (diff x y hlt hb he)
  refine ⟨c,?_⟩
  intro x y p
  have he : x = y := by
    induction p with
    | refl => rfl
    | tail _ hp ih => exact ih.trans (same hp.1 hp.2)
  rw [he,inv_mul_cancel]
  exact one_mem ..

theorem upper (T W : G) (r D : ℕ) : Colors T W (4^(r+1)) r D :=
  greedy (ball_upper T W r) D

end Contour
