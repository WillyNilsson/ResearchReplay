import Borel.Stable
import Mathlib.Data.Fintype.BigOperators

/-! Folding a two-sheet partition into an integer flow with exact row and
column sums. The last theorem is a finite-neighbourhood obstruction to
any improvement of both degree bounds, even allowing loops. -/

namespace BorelRepair
open Set
open scoped Classical
variable {X : Type*} {I : Type} [MeasurableSpace X] [Fintype I]

def outflow (h : I → X → ℤ) (x : X) := ∑ i, h i x
def inflow (g : I → X ≃ X) (h : I → X → ℤ) (x : X) := ∑ i, h i ((g i).symm x)
noncomputable def hit (A : Set X) (x : X) := A.indicator (fun _ => (1:ℤ)) x

/-- Fold any finite family of labelled source and target sheets.
Each pair of sheets uses the same fixed list of folded ambient motions. -/
theorem layered_flow {J : Type} [Fintype J] (A B : J → Set X) (g : I → X ≃ X)
    (p : J → J → I → Set X)
    (hs : ∀ a, Tiles (A a) (fun z : J × I => p a z.1 z.2))
    (ht : ∀ b, Tiles (B b)
      (fun z : J × I => g z.2 '' p z.1 b z.2)) :
    ∃ h : I → X → ℤ, (∀ i, Measurable (h i)) ∧ (∀ i x, 0 ≤ h i x) ∧
      (∀ x, outflow h x = ∑ a, hit (A a) x) ∧
      (∀ x, inflow g h x = ∑ b, hit (B b) x) := by
  let h (i : I) (x : X) := ∑ a, ∑ b, hit (p a b i) x
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · intro i
    apply Finset.measurable_fun_sum
    intro a _
    apply Finset.measurable_fun_sum
    intro b _
    exact measurable_const.indicator ((hs a).borel (b,i))
  · intro i x
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) x
  · intro x
    have r (a : J) : ∑ b, ∑ i, hit (p a b i) x =
        hit (A a) x := by
      simpa only [hit, Fintype.sum_prod_type] using (hs a).count x
    unfold outflow h
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (γ := I), r]
  · intro x
    have r (b : J) : ∑ a, ∑ i, hit (p a b i) ((g i).symm x) =
        hit (B b) x := by
      have t := (ht b).count x
      simp only [Fintype.sum_prod_type] at t
      refine Eq.trans ?_ t
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro i _
      simp [hit, Set.indicator]
    unfold inflow h
    simp_rw [show ∀ i, ∑ a, ∑ b, hit (p a b i) ((g i).symm x) =
      ∑ b, ∑ a, hit (p a b i) ((g i).symm x) from fun i => Finset.sum_comm]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (γ := I), r]

/-- Labels 0 and 1 designate the profile and a common auxiliary sheet.
Each pair of sheets uses the same fixed list of folded ambient motions. -/
theorem folded_flow {A B Q : Set X} (g : I → X ≃ X)
    (p : Fin 2 → Fin 2 → I → Set X)
    (hs : ∀ a, Tiles (if a = 0 then A else Q) (fun z : Fin 2 × I => p a z.1 z.2))
    (ht : ∀ b, Tiles (if b = 0 then B else Q)
      (fun z : Fin 2 × I => g z.2 '' p z.1 b z.2)) :
    ∃ h : I → X → ℤ, (∀ i, Measurable (h i)) ∧ (∀ i x, 0 ≤ h i x) ∧
      (∀ x, outflow h x = hit A x + hit Q x) ∧
      (∀ x, inflow g h x = hit B x + hit Q x) := by
  simpa [Fin.sum_univ_two] using
    layered_flow (fun a : Fin 2 => if a = 0 then A else Q)
      (fun b : Fin 2 => if b = 0 then B else Q) g p hs ht

omit [MeasurableSpace X] in
/-- If a source and all of its possible destinations have divergence one,
some vertex has total outgoing traffic at least two. -/
theorem traffic_obstruction (g : I → X ≃ X) (h : I → X → ℤ)
    (hn : ∀ i x, 0 ≤ h i x) (x : X)
    (atx : outflow h x - inflow g h x = 1)
    (atdest : ∀ i, 0 < h i x → outflow h (g i x) - inflow g h (g i x) = 1) :
    ∃ i, 2 ≤ outflow h (g i x) := by
  have pos : 0 ≤ inflow g h x := Finset.sum_nonneg fun i _ => hn i _
  have one : 0 < ∑ i, h i x := by unfold outflow at atx; omega
  have ex : ∃ i, 0 < h i x := by
    by_contra! hle
    exact one.not_ge (Finset.sum_nonpos fun i _ => hle i)
  obtain ⟨i, hi⟩ := ex
  have le : h i x ≤ inflow g h (g i x) := by
    have m := Finset.single_le_sum (f := fun j => h j ((g j).symm (g i x)))
      (fun j _ => hn j _) (Finset.mem_univ i)
    simpa only [Equiv.symm_apply_apply, inflow] using m
  have d := atdest i hi
  exact ⟨i, by omega⟩

omit [MeasurableSpace X] in
/-- Each arrow can carry at most the permitted surplus at its destination.
A source of one unit then needs at least the reciprocal number of moves. -/
theorem traffic_card (g : I → X ≃ X) (h : I → X → ℝ)
    (hn : ∀ i x, 0 ≤ h i x) (x : X) {ε : ℝ} (he : 0 ≤ ε)
    (atx : (∑ i, h i x) - (∑ i, h i ((g i).symm x)) = 1)
    (atdest : ∀ i, 0 < h i x →
      (∑ j, h j (g i x)) - (∑ j, h j ((g j).symm (g i x))) = 1)
    (bound : ∀ y, (∑ i, h i y) ≤ 1 + ε) :
    1 ≤ (Fintype.card I : ℝ) * ε := by
  have pos : 0 ≤ ∑ i, h i ((g i).symm x) := Finset.sum_nonneg fun i _ => hn i _
  have small (i : I) : h i x ≤ ε := by
    by_cases hi : 0 < h i x
    · have m := Finset.single_le_sum (f := fun j => h j ((g j).symm (g i x)))
        (fun j _ => hn j _) (Finset.mem_univ i)
      simp only [Equiv.symm_apply_apply] at m
      linarith [bound (g i x), atdest i hi]
    · exact (le_of_not_gt hi).trans he
  calc
    1 ≤ ∑ i, h i x := by linarith
    _ ≤ ∑ _i : I, ε := Finset.sum_le_sum fun i _ => small i
    _ = _ := by simp

#print axioms layered_flow
#print axioms traffic_card
end BorelRepair
#print axioms BorelRepair.folded_flow
#print axioms BorelRepair.traffic_obstruction
