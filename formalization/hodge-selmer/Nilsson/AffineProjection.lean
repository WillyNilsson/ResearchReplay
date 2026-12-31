module

public import Nilsson.AffineTests
import Mathlib.Tactic.DeriveFintype

/-! Reconstruction in the first quotient. The proof uses all exterior
coefficients, including chains supplied as arbitrary linear combinations. -/
@[expose] public section
noncomputable section
namespace Nilsson.Affine
open Module exteriorPower Letter

deriving instance Fintype for Letter

variable {m : ℕ}

def readSlot : Letter m → Fin (m+2)
  | o => 0
  | f _ | h _ => Fin.succ 0
  | u t => slot t

theorem full_injective (a : Letter m) (ha : tangent a = 1) :
    Function.Injective (full o a) := by
  apply Function.LeftInverse.injective (g := readSlot)
  have he : readSlot a = Fin.succ 0 := by cases a <;> first | rfl | contradiction
  intro t
  exact Fin.cases rfl (fun i => Fin.cases he (fun _ => rfl) i) t

theorem coordinate (a b : Letter m) (ha : tangent a = 1) :
    coeff (full o a) (term (full o b)) = if a = b then 1 else 0 := by
  split
  · next h => subst b; exact coeff_self (full_injective a ha)
  · next h =>
    by_contra hn
    obtain ⟨σ,he⟩ := permutation hn
    have hl : ∀ t, a ≠ full o b t := by
      intro t
      refine Fin.cases (by intro h; rw [h] at ha; contradiction) (fun i => ?_) t
      exact Fin.cases h (fun j => by intro e; rw [e] at ha; contradiction) i
    exact hl _ (he (Fin.succ 0))

theorem has_tangent (w : Word m) (hw : Function.Injective w) :
    ∃ t, tangent (w t) = 1 := by
  by_contra! h
  let q : Letter m → Fin (m+1) := fun
    | u i => i.succ
    | _ => 0
  let r : Fin (m+1) → Letter m := Matrix.vecCons o u
  have he (t : Fin (m+2)) : r (q (w t)) = w t := by
    have ha := h t
    cases e : w t <;> simp [e,tangent] at ha <;> rfl
  have hi : Function.Injective (q ∘ w) := by
    intro i j e
    exact hw ((he i).symm.trans ((congrArg r e).trans (he j)))
  have hc := Fintype.card_le_of_injective _ hi
  simp at hc

/-- A nonzero word of weight at most one is, up to sign, an ordinary
tangent word with all parameters present. -/
theorem leading (w : Word m) (hc : count w ≤ 1) (hn : term w ≠ 0) :
    ∃ a : Letter m, tangent a = 1 ∧
      (term w = term (full o a) ∨ term w = -term (full o a)) := by
  have hw : Function.Injective w := by
    intro i j e'
    by_contra hij
    exact hn ((ιMulti ℚ (m+2) (M := V m)).map_eq_zero_of_eq _
      (i := i) (j := j) (congrArg e e') hij)
  obtain ⟨p,hp⟩ := has_tangent w hw
  have only (i : Fin (m+2)) (hi : i ≠ p) : tangent (w i) = 0 := by
    have he := Finset.sum_erase_add _ (fun j => tangent (w j)) (Finset.mem_univ p)
    have h := Finset.single_le_sum (f := fun j => tangent (w j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
    unfold count at hc
    omega
  have recov (i : Fin (m+2)) : full o (w p) (readSlot (w i)) = w i := by
    by_cases h : i = p
    · subst i
      cases w p <;> rfl
    have e := only i h
    cases he : w i <;> first | rfl | rw [he] at e; contradiction
  have hi : Function.Injective (readSlot ∘ w) := by
    intro i j e
    exact hw ((recov i).symm.trans ((congrArg (full o (w p)) e).trans (recov j)))
  let σ : Equiv.Perm (Fin (m+2)) := Equiv.ofBijective _ hi.bijective_of_finite
  have he : term w = Equiv.Perm.sign σ • term (full o (w p)) := by
    unfold term
    rw [← (ιMulti ℚ (m+2)).map_perm]
    congr 1
    funext i
    exact congrArg e (recov i).symm
  refine ⟨_,hp,?_⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · left; simpa [h] using he
  · right; simpa [h] using he

theorem term_span (m : ℕ) :
    Submodule.span ℚ (Set.range (term (m := m))) = ⊤ := by
  have he : Submodule.span ℚ (Set.range (e (m := m))) = ⊤ := by
    have e₀ : (e (m := m)) = (Pi.basisFun ℚ (Letter m) : Letter m → V m) := by
      funext i
      simp [Pi.basisFun_apply,e]
    rw [e₀, Basis.span_eq]
  apply top_unique
  rw [← ιMulti_span_of_span ℚ (m+2) _ he, Submodule.span_le]
  rintro _ ⟨v,hv,rfl⟩
  choose w hw using fun i => hv (Set.mem_range_self i)
  exact Submodule.subset_span ⟨w, by rw [term,show e ∘ w = v from funext hw]⟩

def horizontalPart (x : D m) : D m :=
  ∑ i : Fin m, coeff (full o (f i)) x • term (full o (f i))

def verticalPart (x : D m) : D m :=
  ∑ i : Fin m, coeff (full o (h i)) x • term (full o (h i))

def leadingPart (x : D m) := horizontalPart x + verticalPart x

theorem leading_add (x y : D m) : leadingPart (x+y) = leadingPart x + leadingPart y := by
  simp only [leadingPart,horizontalPart,verticalPart,map_add,add_smul,Finset.sum_add_distrib]
  exact add_add_add_comm _ _ _ _

theorem leading_smul (c : ℚ) (x : D m) : leadingPart (c • x) = c • leadingPart x := by
  simp only [leadingPart,horizontalPart,verticalPart,map_smul,smul_eq_mul,smul_add,
    Finset.smul_sum,smul_smul]

theorem leading_basis (a : Letter m) (ha : tangent a = 1) :
    leadingPart (term (full o a)) = term (full o a) := by
  cases a <;> first | contradiction |
    simp [leadingPart,horizontalPart,verticalPart,coordinate (f _) _ rfl,
      coordinate (h _) _ rfl,ite_smul]

theorem leading_vanish (x : D m) (hx : x ∈ filtration m 1) : leadingPart x = 0 := by
  have e (a : Letter m) (ha : tangent a = 1) : coeff (full o a) x = 0 :=
    detect (by rw [full_count,ha]; simp [tangent]) hx
  simp [leadingPart,horizontalPart,verticalPart,e (f _) rfl,e (h _) rfl]

theorem reconstruct (x : D m) : x - leadingPart x ∈ filtration m 1 := by
  have hx : x ∈ Submodule.span ℚ (Set.range (term (m := m))) := by rw [term_span]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    by_cases h : term w ∈ filtration m 1
    · rwa [leading_vanish _ h, sub_zero]
    have hn : term w ≠ 0 := fun he => h (he.symm ▸ (filtration _ _).zero_mem)
    obtain ⟨a,ha,e|e⟩ := leading w (le_of_not_gt fun hw => h (term_mem hw)) hn
    · rw [e,leading_basis a ha,sub_self]; exact (filtration _ _).zero_mem
    · rw [e, ← neg_one_smul ℚ (term (full o a)), leading_smul, leading_basis a ha,
        sub_self]
      exact (filtration _ _).zero_mem
  | zero => simp [leadingPart,horizontalPart,verticalPart]
  | add x y _ _ hx hy =>
    rw [leading_add,add_sub_add_comm]
    exact (filtration _ _).add_mem hx hy
  | smul a x _ hx =>
    rw [leading_smul,← smul_sub]
    exact (filtration _ _).smul_mem _ hx

end Nilsson.Affine
