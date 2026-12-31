module

public import Nilsson.GoldInitial
public import Nilsson.GoldVertical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Conditional four-corner theorem from the pre-designation witness mass

The two laws compared in the pairing argument are kept separate. The
first is the pool of witnesses before designation. The second is the
paired sample conditioned on outside data, common edges and the k-set.
Projection error, edge error and moment bounds are explicit.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Goldfeld

variable {K : Type*} [Field K] [CharZero K] {O : Subring K} {ρ : O →+* ZMod 2}
  {Γ G : Type*} [Mul Γ] [Fintype G] {hρ : Residue ρ} {u : K}
  {A Ω I : Type*} {U D : Ω → Type*} [Fintype A] [Fintype Ω] [DecidableEq I]
  [∀ o, Fintype (U o)] [∀ o, Fintype (D o)] {r k n : ℕ}

open Window

/-- Inputs of the finite comparison. The zeroth law is on the successful
witnesses. The latter law may have a different index type. The support
bound for the matching tag is derived from the reference equations. -/
structure Comparison (T : Sample.Pool A I Bit r k n) (W : Window I U)
    (P : ∀ o, Finset I → Draw I (U o) (D o)) (R : Ω → Reference O Γ G)
    (hρ : Residue ρ) where
  tag : ∀ o, U o ↪ ↥((R o).matchSet hρ)
  B : ℝ
  δ : ℝ
  e : ℝ
  pos : 0 < B
  ratio : 0 < r
  err : 0 ≤ e
  moment : (∑ o, W.μ o * (Nat.card (R o).space : ℝ)^2) ≤ B
  projection : |W.mass k (oneDraw P) - T.success| ≤ δ
  zeros : ∀ o t J, 0 < twoDraws P o t J →
    k ≤ (W.zeros o t).card ∧ (W.slots o).card ≤ 2*r*((W.zeros o t).card+1-k)
  balanced : ∀ o, ∀ J ∈ (W.slots o).powersetCard k, (P o J).Balanced J n
  edge : ∀ o, ∀ J ∈ (W.slots o).powersetCard k, (P o J).EdgeBound J e
  margin : 0 ≤ T.total / (2*r) - δ

namespace Comparison

variable {T : Sample.Pool A I Bit r k n} {W : Window I U}
  {P : ∀ o, Finset I → Draw I (U o) (D o)} {R : Ω → Reference O Γ G}
  (C : Comparison T W P R hρ)

/-- Explicit net saving before removing the weight. -/
def saving : ℝ :=
  (T.total / (2*r) - C.δ)^2 / C.B - 2*((1/2 : ℝ)^n + C.e) * (T.total + C.δ)

variable [∀ o, Finite (R o).space]

/-- End-to-end lower bound for successful vertical pairs. Only the original
witness mass and the comparison parameters occur in this lower bound. -/
theorem mass_lower :
    C.saving / ((2*r : ℕ) : ℝ)^k ≤ W.raw k (twoDraws P) := by
  have hp := abs_le.mp C.projection
  have h₁ : T.total / (2*r) - C.δ ≤ W.mass k (oneDraw P) := by
    linarith only [hp.1, T.bounds.1]
  have h₂ : W.mass k (oneDraw P) ≤ T.total + C.δ := by
    linarith only [hp.2, T.bounds.2]
  have hr := C.ratio
  refine W.vertical_pair k P R hρ C.tag C.pos (by positivity) C.margin C.err
    C.moment h₁ h₂ ?_ C.balanced C.edge
  intro o t J hj
  obtain ⟨hm,hd⟩ := C.zeros o t J hj
  exact Sample.weight_le hm hd J

/-- If the saving is positive, a genuine pair with the tagged cochains
produces the four positions, integral columns and odd polar of (P2).
The row and transfer assumptions are local to successful pairs. -/
theorem square_test (hs : 0 < C.saving) (hu : Ramified O u)
    (p : ∀ o, Finset I → D o → Γ → Row ρ G)
    (windows : ∀ o, Finset I → D o → D o → Fin 4 → Set Γ)
    (tags : ∀ o, ∀ J ∈ (W.slots o).powersetCard k, Tagged (P o J) (p o J) (R o) (C.tag o))
    (arith : ∀ o, ∀ J ∈ (W.slots o).powersetCard k, ∀ t x y, (P o J).Hit J t x y →
      ∃ S : Sites Γ, Transfer (P o J) (p o J) J x y S (windows o J x y)) :
    ∃ o J t x y, J ∈ (W.slots o).powersetCard k ∧ 0 < W.μ o ∧ (P o J).Hit J t x y ∧
    ∃ γ : Fin 4 → Γ, (∀ i, γ i ∈ windows o J x y i) ∧
    let a := fun i => (p o J x (γ i)).stack (p o J y (γ i))
    (∀ i, a i ∈ regularLattice O G ∧
      ∀ b ∈ regularLattice O G, sumWeil b (regularC u (a i)) ∈ O) ∧
    ∃ z : O, (z : K) = sumWeil (a 0 + a 1) (regularC u (a 2 + a 3)) +
      sumWeil (regularC u (a 0 + a 1)) (a 2 + a 3) ∧ ρ z = 1 := by
  have hr := C.ratio
  have hp : 0 < W.raw k (twoDraws P) :=
    lt_of_lt_of_le (div_pos hs (by positivity)) C.mass_lower
  obtain ⟨o,J,t,x,y,hJ,hμ,hxy⟩ := Window.hit_of_pos hp
  obtain ⟨_,ht⟩ := arith o J hJ t x y hxy
  exact ⟨o,J,t,x,y,hJ,hμ,hxy,hxy.test hu (tags o J hJ) ht⟩

end Comparison
end Nilsson.Goldfeld
end

