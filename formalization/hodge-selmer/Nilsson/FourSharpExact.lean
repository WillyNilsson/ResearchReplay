module

public import Nilsson.FourSharpCup
public import Nilsson.FourSharpFinite

/-!
# The cost of the unbalanced line and the finite-power parameters

Within the enlarged class of all tensors passing the diagonal and
circle tests, the prescribed determinant with its CM completion has
exact input length d+a. The lower bound therefore applies even when
the allowed inputs are restricted to actual Hodge tensors.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp

open Function Finset Equiv

variable {K I : Type*} [Field K] {d a : ℕ}

namespace Labels

variable (L : Labels I d)

theorem line_invariant {u : Fin d → I} {z : Fin a → I}
    (hu : ∀ i, L.tag (u i) = some i) (hs : ∀ i, L.coeff (u i) = 1)
    (hz : ∀ i, L.tag (z i) = none) (he : ∀ i, L.hod (z i) = -1)
    (sum : ∑ j, L.sig j = (a:ℤ)) {x} (h : line K u z x ≠ 0) : L.Invariant x := by
  obtain ⟨σ,rfl⟩ := line_slots h
  have hw (f : I → ℤ) :
      weight f (Sum.elim (u ∘ σ) z) = (∑ i, f (u i)) + ∑ j, f (z j) := by
    rw [weight,Fintype.sum_sum_type]
    exact congrArg (· + ∑ j, f (z j)) (Equiv.sum_comp σ (fun i => f (u i)))
  constructor
  · intro j k
    simp [hw,mark,hu,hz,hs]
  have hh (i : Fin d) : L.hod (u i) = L.sig i := by
    rw [L.active _ _ (hu i),hs,one_mul]
  simp [hw,hh,he,sum]

theorem exact_length [Fintype I] (u : Fin d → I) (z : Fin a → I)
    (hu : ∀ i, L.tag (u i) = some i) (hs : ∀ i, L.coeff (u i) = 1)
    (hz : ∀ i, L.tag (z i) = none) (he : ∀ i, L.hod (z i) = -1)
    (sum : ∑ j, L.sig j = (a:ℤ)) {P D : I → I → K}
    (hp : Neutral L.total P) (hd : Neutral L.total D) (hdim : 0 < d) (b : ℕ) :
    Generated (L.tested K b) P D (line K u z) ↔ d+a ≤ b := by
  constructor
  · intro h
    have hh := L.determinant_bound u z hu hs hz hp hd hdim h
    rw [sum,abs_of_nonneg (Int.natCast_nonneg _)] at hh
    omega
  intro h
  apply Generated.start
  exact ⟨by simpa,fun _ hh => L.line_invariant hu hs hz he sum hh⟩

/-- Capacity of the exterior complement implies that every
nontrivial linear obstruction has cost at most twice P. -/
theorem finite_cost [Fintype I] {U : Type} [Fintype U]
    {p q g m : ℕ} (hg : 4 ≤ g) (hq : 2 ≤ q) (hp : q ≤ p) (hm : 1 ≤ m)
    (dim : d = p+q) (hd : d ≤ g) (sig : |∑ j, L.sig j| = (p:ℤ)-q)
    (count : ∀ z : ℤ, |z| = 1 → #{i | L.trivial i = z} ≤ m*(g-d))
    {x : U → I} (hx : Injective x) (h : L.Invariant x) (hn : weight L.total x ≠ 0) :
    d + (p-q) ≤ 2 * cutoff g m := by
  have hs : p-q ≤ m*(g-d) := by
    by_contra! h'
    exact hn (L.omit_test (by omega) hx h count (by omega))
  subst d
  have hh := finite_signature hg hq hp hm hd hs
  omega

end Labels

/-- Optimization over all unbalanced signatures and CM complements.
An unbalanced determinant in codimension j has p≤j and j+p≤mg.
The lower bound uses q=2, with no restriction on the other signatures. -/
theorem finite_max {g m j : ℕ} (hg : 4 ≤ g) (hm : 1 ≤ m)
    (hj : 2 ≤ j) (ht : j ≤ m*g-2) :
    IsGreatest {l | ∃ p q : ℕ, 2 ≤ q ∧ q ≤ p ∧ p+q ≤ g ∧ p-q ≤ m*(g-(p+q)) ∧
      p ≤ j ∧ j+p ≤ m*g ∧ l = 2*p} (2 * half g m j) := by
  obtain ⟨ha,hb,hc,hd,he⟩ := finite_target hg hm hj ht
  refine ⟨⟨_,2,le_rfl,ha,hb,hc,hd,he,rfl⟩,?_⟩
  rintro _ ⟨p,q,hq,hp,hd,hs,hj',ht',rfl⟩
  have hh := finite_signature hg hq hp hm hd hs
  unfold half
  omega

theorem over_powers {g : ℕ} (hg : 4 ≤ g) :
    IsGreatest {l | ∃ m j : ℕ, 1 ≤ m ∧ 2 ≤ j ∧ j ≤ m*g-2 ∧ l = 2*half g m j}
      (maximum g) := by
  let p := max 2 (g-3)
  have he : maximum g = 2*p := by unfold p maximum; omega
  rw [he]
  constructor
  · let m := g
    have hp : 2 ≤ p := le_max_left _ _
    have ht : p ≤ g-2 := by unfold p; omega
    have hm : 1 ≤ m := by unfold m; omega
    have hh : 2*g ≤ m*g := Nat.mul_le_mul_right _ (by unfold m; omega)
    have hc : p ≤ cutoff g m := by
      apply (cutoff_iff hp hg).mpr
      refine ⟨by omega,?_⟩
      by_cases h : p = 2
      · omega
      have h₁ : 1 ≤ g-(p+2) := by unfold p at *; omega
      have h₂ := Nat.mul_le_mul_left m h₁
      unfold m at *
      omega
    exact ⟨m,p,hm,hp,by omega,by unfold half; omega⟩
  rintro _ ⟨m,j,hm,hj,ht,rfl⟩
  obtain ⟨ha,hb,hc,_⟩ := finite_target hg hm hj ht
  by_cases h : half g m j + 2 = g
  · rw [show g-(half g m j+2) = 0 by omega,mul_zero] at hc
    unfold p
    omega
  unfold p
  omega

end Nilsson.FourSharp

#print axioms Nilsson.FourSharp.Labels.exact_length
#print axioms Nilsson.FourSharp.Labels.finite_cost
#print axioms Nilsson.FourSharp.finite_max
#print axioms Nilsson.FourSharp.over_powers
