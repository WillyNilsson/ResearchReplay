module

public import Nilsson.ShaAffineH1
import Mathlib.Tactic.Abel

/-! Explicit nullhomotopy after doubling a cyclic quotient.
The argument works even for an unnormalized binary 2-cocycle. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase

namespace Cyclic
variable (u : ℕ → ℕ → F)

def Law := ∀ i j k, u i j + u (i+j) k = u i (j+k) + u j k

def primitive : ℕ → F
  | 0 => u 0 0
  | i+1 => primitive i + u i 1

theorem primitive_succ (j : ℕ) : primitive u (j+1) = primitive u j + u j 1 := rfl

theorem primitive_boundary (h : Law u) (i j : ℕ) :
    primitive u (i+j) - primitive u i - primitive u j = u i j := by
  induction j with
  | zero =>
    have he := h i 0 0
    simp only [Nat.add_zero,add_right_inj] at he
    rw [Nat.add_zero,sub_self,zero_sub,primitive,ZModModule.neg_eq_self,he]
  | succ j ih =>
    rw [← Nat.add_assoc,primitive_succ u (i+j),primitive_succ u j]
    calc
      _ = (primitive u (i+j) - primitive u i - primitive u j) + u (i+j) 1 - u j 1 := by abel
      _ = _ := by rw [ih,h,add_sub_cancel_right]

theorem primitive_period (n : ℕ) (h : ∀ i, u (i+n) 1 = u i 1) (i : ℕ) :
    primitive u (i+2*n) = primitive u i := by
  have he (j : ℕ) : primitive u (j+n) = primitive u j + primitive u n - primitive u 0 := by
    induction j with
    | zero => rw [Nat.zero_add]; abel
    | succ j ih =>
      rw [show j+1+n = j+n+1 by omega,primitive_succ u (j+n),ih,h,primitive_succ u j]
      abel
  rw [two_mul,← Nat.add_assoc,he,he]
  have hz (x : F) : x+x=0 := by exact ZModModule.add_self x
  calc
    _ = primitive u i + (primitive u n+primitive u n) - (primitive u 0+primitive u 0) := by abel
    _ = _ := by rw [hz,hz,add_zero,sub_zero]

theorem primitive_mod (n : ℕ) (h : ∀ i, u (i+n) 1 = u i 1) (i : ℕ) :
    primitive u (i % (2*n)) = primitive u i := by
  have he (k : ℕ) : primitive u (i % (2*n) + 2*n*k) = primitive u (i % (2*n)) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,primitive_period u n h,ih]
  exact ((congrArg (primitive u) (Nat.mod_add_div i (2*n))).symm.trans (he _)).symm

end Cyclic

variable {Γ : Type*} [Group Γ]

/-- The cocycle factors through one cyclic quotient and the degree
map admits a lift to twice its order. σ represents Frobenius. -/
def CyclicInflation (k : Γ → Γ → F) :=
  ∃ (n : ℕ) (_ : 0 < n) (σ : Γ) (d : Γ → ℕ),
    (∀ g h, d (g*h) ≡ d g + d h [MOD 2*n]) ∧
    (∀ i : ℕ, k (σ^(i+n)) σ = k (σ^i) σ) ∧
    (∀ g h, k g h = k (σ^(d g)) (σ^(d h)))

theorem cyclic_boundary (k : Γ → Γ → F) (hk : Closed k) (hc : CyclicInflation k) :
    ∃ c : Γ → F, k = Boundary c := by
  obtain ⟨n,_,σ,d,hd,hσ,he⟩ := hc
  let u (i j : ℕ) := k (σ^i) (σ^j)
  have hl : Cyclic.Law u := by
    intro i j r
    simp only [u,pow_add]
    exact hk _ _ _
  have hp (i : ℕ) : u (i+n) 1 = u i 1 := by simp only [u,pow_one,hσ]
  refine ⟨fun g => Cyclic.primitive u (d g),?_⟩
  ext g h
  have hm : Cyclic.primitive u (d (g*h)) = Cyclic.primitive u (d g+d h) :=
    ((Cyclic.primitive_mod u n hp _).symm.trans
      (congrArg (Cyclic.primitive u) (hd g h))).trans (Cyclic.primitive_mod u n hp _)
  simp only [Boundary,hm,Cyclic.primitive_boundary u hl]
  exact he g h

namespace Local
variable {P C : Type*} [Fintype P] [AddCommGroup C] {ι : F →+ C}
attribute [local instance] Local.gg Local.ge Local.me Local.fe
variable (L : Local P ι)

theorem cyclic_zero (u : P → F) (a b : L.E) (hc : CyclicInflation (L.normalCup u a b)) :
    L.difference u = 0 := by
  obtain ⟨c,he⟩ := cyclic_boundary _ (L.normal_closed u a b) hc
  rw [L.normalized u a b]
  change L.inv (embed ι (L.normalCup u a b)) = 0
  rw [he,L.boundary]

end Local
end Nilsson.ShaBase
end
