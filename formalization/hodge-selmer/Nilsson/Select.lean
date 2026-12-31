module

public import Nilsson.Density
import Mathlib.Tactic.FinCases

/-! A six-place coefficient table only requires constancy in a singly occurring
block. The stronger order-homogeneity of the manuscript is unnecessary. -/
@[expose] public section
noncomputable section
namespace Nilsson.Obstruction
open Matrix
variable {J E I : Type*} [AddCommGroup E] [Module F E] {L : ℕ}

theorem extend_dual {v : J → E} (h : LinearIndependent F v) (f : J → F) :
    ∃ p : E →ₗ[F] F, ∀ j, p (v j) = f j := by
  obtain ⟨r, hr⟩ := (Finsupp.linearCombination F v).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h)
  refine ⟨(Finsupp.linearCombination F f).comp r, fun j => ?_⟩
  have he := LinearMap.congr_fun hr (Finsupp.single j 1)
  simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
    LinearMap.id_apply] at he
  simp [he]

theorem dual_box (u : J → E) (x y : E) (X Y : Fin L → E)
    (hi : LinearIndependent F (Sum.elim u (Fin.cons x (Fin.cons y (Fin.append X Y))))) :
    ∃ P Q : Fin L → E →ₗ[F] F,
      (∀ a i, P a (X i) = if i = a then 1 else 0) ∧
      (∀ a i, Q a (Y i) = if i = a then 1 else 0) ∧
      (∀ a i, P a (Y i) = 0) ∧ (∀ a i, Q a (X i) = 0) ∧
      (∀ a, P a x = 0) ∧ (∀ a, P a y = 0) ∧
      (∀ a, Q a x = 0) ∧ (∀ a, Q a y = 0) ∧
      (∀ a i, P a (u i) = 0) ∧ (∀ a i, Q a (u i) = 0) := by
  let f (s t : Fin L → F) := Sum.elim (fun _ : J => (0:F))
    (Fin.cons 0 (Fin.cons 0 (Fin.append s t)))
  let e (a i : Fin L) : F := if i = a then 1 else 0
  choose P hP using fun a => extend_dual hi (f (e a) 0)
  choose Q hQ using fun a => extend_dual hi (f 0 (e a))
  refine ⟨P,Q,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun a i => by simpa [f,e] using hP a (Sum.inr (Fin.castAdd L i).succ.succ)
  · exact fun a i => by simpa only [f,e, Sum.elim_inr, Fin.cons_succ, Fin.append_right, Pi.zero_apply] using hQ a (Sum.inr (Fin.natAdd L i).succ.succ)
  · exact fun a i => by simpa only [f,e, Sum.elim_inr, Fin.cons_succ, Fin.append_right, Pi.zero_apply] using hP a (Sum.inr (Fin.natAdd L i).succ.succ)
  · exact fun a i => by simpa [f] using hQ a (Sum.inr (Fin.castAdd L i).succ.succ)
  · exact fun a => by simpa [f] using hP a (.inr 0)
  · exact fun a => by simpa [f] using hP a (.inr (Fin.succ 0))
  · exact fun a => by simpa [f] using hQ a (.inr 0)
  · exact fun a => by simpa [f] using hQ a (.inr (Fin.succ 0))
  · exact fun a i => hP a (.inl i)
  · exact fun a i => hQ a (.inl i)

def place [Fintype I] (r : Idx I ↪ Fin L) (v : Long I) (i : Fin L) : F :=
  ∑ j : Idx I, if r j = i then v j else 0

theorem point_place [Fintype I] (x : E) (X : Fin L → E) (r : Idx I ↪ Fin L) (v : Long I) :
    point x X (place r v) = x + ∑ j, v j • X (r j) := by
  unfold point place
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  simp [ite_smul]

def Fits (I : Type*) (L : ℕ) : Prop :=
  ∀ c : (Fin 6 → Fin L) → F, ∃ f : ((Bool × I) × Fin 5) ↪ Fin L,
    ∀ (g : Fin 6 → Bool × I) (a b : Fin 6 → Fin 5) (k : Fin 6),
      (∀ j, j ≠ k → g j ≠ g k) → (∀ j, j ≠ k → a j = b j) →
      c (fun j => f (g j, a j)) = c (fun j => f (g j, b j))

def select (f : ((Bool × I) × Fin 5) ↪ Fin L) (t : Bool) : Idx I ↪ Fin L where
  toFun i := f ((t,i.1),i.2)
  inj' := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    simpa using f.injective h

theorem select_stable [DecidableEq I] (hfit : Fits I L)
    (C : Fin L → Fin L → Fin L → Fin L → Fin L → Fin L → F) :
    ∃ r s : Idx I ↪ Fin L, ∀ T : Big I →ₗ[F] Big I →ₗ[F] Big I,
      (∀ a b d e i j : Idx I, T (single a b 1) (single d e 1) i j =
        C (r a) (s b) (r d) (s e) (r i) (s j)) → Stable T := by
  obtain ⟨f, hf⟩ := hfit fun t => C (t 0) (t 1) (t 2) (t 3) (t 4) (t 5)
  refine ⟨select f false, select f true, fun T h => ?_⟩
  constructor
  · rintro l r hl a b d e i ⟨j,k⟩
    unfold E
    rw [h,h]
    exact hf ![(false,l),(true,l),(false,l),(true,l),(false,r),(true,j)]
      ![a,b,d,e,i,k] ![a,b,d,e,4,k] 4
      (by intro n; fin_cases n <;> simp [hl]) (by intro n; fin_cases n <;> simp)
  · rintro l s hl a b d e ⟨i,k⟩ j
    unfold E
    rw [h,h]
    exact hf ![(false,l),(true,l),(false,l),(true,l),(false,i),(true,s)]
      ![a,b,d,e,k,j] ![a,b,d,e,k,4] 5
      (by intro n; fin_cases n <;> simp [hl]) (by intro n; fin_cases n <;> simp)
  · rintro l m hm ⟨i,k⟩ hi a b d e ⟨j,o⟩
    change l ≠ i at hi
    unfold E
    rw [h,h]
    exact hf ![(false,l),(true,l),(false,m),(true,m),(false,i),(true,j)]
      ![a,b,d,e,k,o] ![3,b,d,e,k,o] 0
      (by intro n; fin_cases n <;> simp [Ne.symm hm, Ne.symm hi])
      (by intro n; fin_cases n <;> simp)
end Nilsson.Obstruction
