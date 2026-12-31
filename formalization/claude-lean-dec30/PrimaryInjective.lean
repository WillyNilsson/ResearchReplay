import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# PrimaryInjective

Additive-group components of the "detection" and "fixed vector exactness"
arguments in the manuscript.

1. Detection on `p`-torsion implies injectivity on a `p`-primary group.
   Every element is killed by some power of `p`, and the exponent may be
   unbounded.
2. If `f` is locally nilpotent on an `f`-stable subgroup `S`, then `1 - f`
   is onto on `S`.
3. Fixed vectors are exact across a surjection `π` with `π ∘ f = g ∘ π`,
   provided `1 - f` is onto on `ker π`.
4. Consequence: if `f` is locally nilpotent on `ker π`, then fixed vectors
   lift.

The optional finite filtration statement is not formalized here.
-/

namespace PrimaryInjective

/-- Scope: an additive homomorphism on a `p`-primary group is injective as
soon as it is injective on elements killed by `p`. -/
theorem injective_of_detect_ptorsion {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (p : ℕ) (hprim : ∀ a : A, ∃ n : ℕ, p ^ n • a = 0)
    (hdet : ∀ a : A, p • a = 0 → f a = 0 → a = 0) : Function.Injective f := by
  have key : ∀ n : ℕ, ∀ a : A, p ^ n • a = 0 → f a = 0 → a = 0 := by
    intro n
    induction n with
    | zero => intro a ha _; simpa using ha
    | succ n ih =>
      intro a ha hfa
      have hb : p ^ n • a = 0 := by
        apply hdet
        · rw [smul_smul, ← pow_succ']
          exact ha
        · rw [map_nsmul, hfa, nsmul_zero]
      exact ih a hb hfa
  intro x y hxy
  have h0 : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  obtain ⟨n, hn⟩ := hprim (x - y)
  exact sub_eq_zero.mp (key n _ hn h0)

/-- Scope: if `f` is locally nilpotent on an `f`-stable subgroup `S`, then
`1 - f` maps `S` onto `S`. -/
theorem one_sub_surj_of_locallyNilpotent {A : Type*} [AddCommGroup A]
    (f : A →+ A) (S : AddSubgroup A) (hS : ∀ x ∈ S, f x ∈ S)
    (hnil : ∀ x ∈ S, ∃ n : ℕ, (⇑f)^[n] x = 0) :
    ∀ y ∈ S, ∃ x ∈ S, x - f x = y := by
  intro y hy
  obtain ⟨n, hn⟩ := hnil y hy
  have hmem : ∀ i : ℕ, (⇑f)^[i] y ∈ S := by
    intro i
    induction i with
    | zero => simpa using hy
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact hS _ ih
  have tele : ∀ m : ℕ, (∑ i ∈ Finset.range m, (⇑f)^[i] y)
      - f (∑ i ∈ Finset.range m, (⇑f)^[i] y) = y - (⇑f)^[m] y := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, map_add, Function.iterate_succ_apply']
      set s := ∑ i ∈ Finset.range m, (⇑f)^[i] y
      set a := (⇑f)^[m] y
      have h : (s + a) - (f s + f a) = (s - f s) + (a - f a) := by abel
      rw [h, ih]
      abel
  refine ⟨∑ i ∈ Finset.range n, (⇑f)^[i] y, sum_mem (fun i _ => hmem i), ?_⟩
  rw [tele n, hn, sub_zero]

/-- Scope: exactness of fixed vectors across a surjection `π` with
`π ∘ f = g ∘ π`, assuming `1 - f` is onto on `ker π`. -/
theorem fixed_surj {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (π : A →+ B) (hπ : Function.Surjective π) (f : A →+ A) (g : B →+ B)
    (hcomm : ∀ a, π (f a) = g (π a))
    (hker : ∀ k, π k = 0 → ∃ x, π x = 0 ∧ x - f x = k) :
    ∀ b, g b = b → ∃ a, f a = a ∧ π a = b := by
  intro b hb
  obtain ⟨a0, ha0⟩ := hπ b
  have hk : π (a0 - f a0) = 0 := by rw [map_sub, hcomm, ha0, hb, sub_self]
  obtain ⟨x, hx0, hx⟩ := hker _ hk
  refine ⟨a0 - x, ?_, ?_⟩
  · rw [map_sub]
    have hfx : f x = x - (a0 - f a0) := by
      rw [← hx]
      abel
    rw [hfx]
    abel
  · rw [map_sub, ha0, hx0, sub_zero]

/-- Scope: if `f` acts locally nilpotently on `ker π`, then every `g`-fixed
vector of `B` lifts to an `f`-fixed vector of `A`. -/
theorem fixed_surj_of_nilpotent_on_ker {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (π : A →+ B) (hπ : Function.Surjective π) (f : A →+ A) (g : B →+ B)
    (hcomm : ∀ a, π (f a) = g (π a))
    (hnil : ∀ k, π k = 0 → ∃ n : ℕ, (⇑f)^[n] k = 0) :
    ∀ b, g b = b → ∃ a, f a = a ∧ π a = b := by
  apply fixed_surj π hπ f g hcomm
  intro k hk
  obtain ⟨x, hxS, hx⟩ := one_sub_surj_of_locallyNilpotent f π.ker
    (fun x hx => by
      rw [AddMonoidHom.mem_ker] at hx ⊢
      rw [hcomm, hx, map_zero])
    (fun x hx => hnil x ((AddMonoidHom.mem_ker).mp hx))
    k ((AddMonoidHom.mem_ker).mpr hk)
  exact ⟨x, (AddMonoidHom.mem_ker).mp hxS, hx⟩

end PrimaryInjective

#print axioms PrimaryInjective.injective_of_detect_ptorsion
#print axioms PrimaryInjective.one_sub_surj_of_locallyNilpotent
#print axioms PrimaryInjective.fixed_surj
#print axioms PrimaryInjective.fixed_surj_of_nilpotent_on_ker
