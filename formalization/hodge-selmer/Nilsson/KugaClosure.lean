module

public import Nilsson.KugaPolynomial
public import Nilsson.ZariskiLift

/-! Any compatible point whose orthogonal action lies in the polynomial
closure of the image already belongs to the closed group, provided
that the latter contains the central sign. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module LinearMap

variable {K T : Type*} [Field K] [CharZero K] [AddCommGroup T] [Module K T]
    [FiniteDimensional K T] (Q : QuadraticForm K T) (hn : Regular Q)

local notation "C" => CliffordAlgebra Q
local notation "Aut" => (C ≃ₗ[K] C)

variable (u v : CliffordAlgebra Q ≃ₗ[K] CliffordAlgebra Q)

variable (D : CliffordAlgebra Q ≃ₗ[K] Dual K (CliffordAlgebra Q))
open MatrixClosure
attribute [local instance] finite
variable (H : Subgroup (CliffordAlgebra Q ≃ₗ[K] CliffordAlgebra Q))

omit [FiniteDimensional K T] [CharZero K] in
theorem rel_neg (g : T ≃ₗ[K] T) (r : Rel Q D u g) :
    Rel Q D (LinearEquiv.neg K * u) g := by
  constructor
  · constructor
    · intro a b
      change -u (a * b) = -u a * b
      rw [r.1.right,neg_mul]
    · intro a
      change -u (involute a) = involute (-u a)
      rw [r.1.parity,map_neg]
    · intro a b
      change D (-u a) (-u b) = D a b
      rw [map_neg,map_neg,LinearMap.neg_apply,neg_neg]
      exact r.1.polar a b
  · intro t
    let m : C ≃ₗ[K] C := LinearEquiv.neg K * u
    ext x
    obtain ⟨y,rfl⟩ := m.surjective x
    change m.conj (left Q t) (m y) = left Q (g t) (m y)
    rw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]
    change -u (ι Q t * y) = ι Q (g t) * -u y
    rw [Action.intertwine Q u r.2,mul_neg]

include hn in
theorem closure_lift (hc : Closed (H : Set Aut)) (hs : LinearEquiv.neg K ∈ H)
    (hy : ∀ a ∈ H, Compatible Q a D.toLinearMap) (hu : Compatible Q u D.toLinearMap)
    (g : T ≃ₗ[K] T) (ha : Action Q u g)
    (hd : Locus {f | Image Q H f} g) : u ∈ H := by
  apply lift_closed (Rel Q D) (fun v => rel_neg Q v D) (quadratics Q hn D) H hs hc
    (v := g) ⟨hu,ha⟩
  intro p hp hzero
  apply hd p hp
  rintro f ⟨a,h,hf⟩
  exact hzero f ⟨a,h,hy a h,hf⟩

end Nilsson.Kuga
