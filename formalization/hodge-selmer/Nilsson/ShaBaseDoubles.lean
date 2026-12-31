module

public import Nilsson.ShaBaseParity
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith

/-! A perfect alternating pairing on a finite two-primary group
forces nonzero doubles of order two to occur at least in pairs.
Only left nondegeneracy is used. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase
open Finset
open scoped Classical

variable {G C H : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup C]

def Primary (G : Type*) [AddCommGroup G] := ∀ g : G, ∃ n : ℕ, (2^n : ℕ) • g = 0

def Elementary (G : Type*) [AddCommGroup G] := ∀ g : G, (2:ℕ) • g = 0

def Double (g : G) := g ≠ 0 ∧ (2:ℕ) • g = 0 ∧ ∃ x, (2:ℕ) • x = g

theorem finite_exponent [Finite G] (h : Primary G) :
    ∃ n : ℕ, ∀ g : G, (2^n : ℕ) • g = 0 := by
  let := Fintype.ofFinite G
  choose e he using h
  refine ⟨univ.sup e,fun g => ?_⟩
  have hm : e g ≤ univ.sup e := le_sup (f := e) (mem_univ g)
  rw [← Nat.sub_add_cancel hm,pow_add,mul_smul,he,smul_zero]

theorem two_doubles (hu : ∃ n : ℕ, ∀ g : G, (2^n : ℕ) • g = 0) (pair : G →+ G →+ C)
    (alt : ∀ g, pair g g = 0) (faithful : ∀ g, (∀ t, pair g t = 0) → g = 0)
    (large : ¬ Elementary G) : ∃ a b : G, Double a ∧ Double b ∧ a ≠ b := by
  let d := Nat.find hu
  have hd : ∀ g : G, (2^d : ℕ) • g = 0 := Nat.find_spec hu
  have hm : ∀ k < d, ¬ ∀ g : G, (2^k : ℕ) • g = 0 := fun _ hk => Nat.find_min hu hk
  obtain ⟨r,hr⟩ := not_forall.mp large
  have hl : 2 ≤ d := by
    by_contra! hlt
    have := hd r
    rcases (show d = 0 ∨ d = 1 by omega) with hz|hz <;> simp [hz] at this
    · exact hr (by rw [this,smul_zero])
    exact hr this
  let k := d-1
  obtain ⟨x,hx⟩ := not_forall.mp (hm k (by unfold k; omega))
  obtain ⟨y,hy⟩ := not_forall.mp (mt (faithful _) hx)
  have he : pair x ((2^k : ℕ) • y) ≠ 0 := by
    rw [map_nsmul]
    change pair.flip y ((2^k : ℕ) • x) ≠ 0 at hy
    rw [map_nsmul] at hy
    exact hy
  have hD (z : G) (hz : (2^k : ℕ) • z ≠ 0) : Double ((2^k : ℕ) • z) := by
    refine ⟨hz,?_,(2^(k-1) : ℕ) • z,?_⟩
    · rw [← mul_smul,← pow_succ',show k+1=d by unfold k; omega,hd]
    rw [← mul_smul,← pow_succ',Nat.sub_add_cancel (by unfold k; omega : 1 ≤ k)]
  have hn : (2^k : ℕ) • y ≠ 0 := fun hzero => he (by rw [hzero,map_zero])
  refine ⟨_,_,hD x hx,hD y hn,?_⟩
  intro hab
  exact he (by rw [← hab,map_nsmul,alt,smul_zero])

/-- Injectivity on two-torsion detects injectivity on the entire
two-primary group. No bounded exponent is required. -/
theorem injective_of_two (h : Primary H) (p : H →+ G)
    (hp : ∀ x, (2:ℕ) • x = 0 → p x = 0 → x = 0) : Function.Injective p := by
  have he (d : ℕ) (x : H) (hx : (2^d : ℕ) • x = 0) (hz : p x = 0) : x = 0 := by
    induction d generalizing x with
    | zero => simpa using hx
    | succ d ih =>
      rw [pow_succ,mul_smul] at hx
      exact hp x (ih _ hx (by rw [map_nsmul,hz,smul_zero])) hz
  intro x y heq
  obtain ⟨d,hd⟩ := h (x-y)
  exact sub_eq_zero.mp (he d _ hd (by rw [map_sub,heq,sub_self]))

end Nilsson.ShaBase
end
