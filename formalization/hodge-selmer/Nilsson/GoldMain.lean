module

public import Nilsson.GoldCutoff
public import Nilsson.GoldDyadic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# The finite four-corner theorem over the 2-adic integers

A quantitative mass lower bound for successful integral (P2) tests.
The character comparison and frequency transfer may fail on an
exceptional family of pairs, whose raw mass is charged explicitly.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Goldfeld
open Finset

namespace Draw

open scoped Classical
variable {I U D : Type*} [Fintype D] (P : Draw I U D) (J : Finset I) (t : U)

/-- Independent double draw, counting only toggled successes that also
satisfy an extra pair predicate. -/
def restricted (E : D → D → Prop) : ℝ :=
  ∑ x, P.selected t x * ∑ y,
    if P.toggles x y J ∧ E x y then P.selected t y else 0

theorem decompose (E : D → D → Prop) :
    P.pair J t = P.restricted J t E + P.restricted J t (fun x y => ¬ E x y) := by
  unfold pair restricted
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro y _
  by_cases he : E x y <;> simp [he]

omit [Fintype D] in
private theorem selected_facts {t : U} {x : D} (h : 0 < P.selected t x) :
    P.select x = some t ∧ 0 < P.prob x := by
  unfold selected at h
  split at h
  · exact ⟨by assumption,h⟩
  · exact (lt_irrefl _ h).elim

theorem mono {E E' : D → D → Prop} (h : ∀ x y, P.Hit J t x y → E x y → E' x y) :
    P.restricted J t E ≤ P.restricted J t E' := by
  unfold restricted
  apply sum_le_sum
  intro x _
  rcases (P.selected_nonneg t x).eq_or_lt with hx | hx
  · simp [← hx]
  obtain ⟨sx,px⟩ := P.selected_facts hx
  apply mul_le_mul_of_nonneg_left _ hx.le
  apply sum_le_sum
  intro y _
  rcases (P.selected_nonneg t y).eq_or_lt with hy | hy
  · simp [← hy]
  obtain ⟨sy,py⟩ := P.selected_facts hy
  split
  · next he =>
      rw [ite_eq_left ⟨he.1, h x y ⟨sx,sy,px,py,he.1⟩ he.2⟩]
  · split
    · exact hy.le
    · exact le_rfl

end Draw

namespace Window
variable {Ω I : Type*} {U D : Ω → Type*} [Fintype Ω] [∀ o, Fintype (U o)]
  [∀ o, Fintype (D o)] (W : Window I U) (k : ℕ)
  (P : ∀ o, Finset I → Draw I (U o) (D o))

def tested (E : ∀ o, Finset I → D o → D o → Prop) (o : Ω) (t : U o) (J : Finset I) :=
  (P o J).restricted J t (E o J)

/-- Discard an exceptional family after the collision bound. -/
theorem discard {good test : ∀ o, Finset I → D o → D o → Prop} {L ε : ℝ}
    (hm : L ≤ W.raw k (twoDraws P))
    (hl : W.raw k (tested P (fun o J x y => ¬ good o J x y)) ≤ ε)
    (ht : ∀ o, ∀ J ∈ (W.slots o).powersetCard k, ∀ t x y,
      (P o J).Hit J t x y → good o J x y → test o J x y) :
    L - ε ≤ W.raw k (tested P test) := by
  have he : W.raw k (twoDraws P) =
      W.raw k (tested P good) + W.raw k (tested P (fun o J x y => ¬good o J x y)) := by
    unfold raw
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro o _
    apply sum_congr rfl
    intro t _
    apply sum_congr rfl
    intro J _
    rw [← mul_add, twoDraws, Draw.decompose _ _ _ (good o J)]
    rfl
  have hh : L - ε ≤ W.raw k (tested P good) := by linarith only [hm,hl,he]
  refine hh.trans ?_
  unfold raw
  apply sum_le_sum
  intro o _
  apply sum_le_sum
  intro t _
  apply sum_le_sum
  intro J hJ
  exact mul_le_mul_of_nonneg_left ((P o J).mono J t (ht o J hJ t))
    (mul_nonneg (W.nonneg o) (by positivity))

end Window


namespace Dyadic
variable {Γ G : Type*} [Mul Γ] [Fintype G] [Nonempty G]

/-- Observable output of the integral test on one pair of samples. -/
def passes {D : Type*} (u : ℤ_[2]ˣ) (p : D → Γ → Row red G)
    (windows : D → D → Fin 4 → Set Γ) (x y : D) : Prop :=
  ∃ γ : Fin 4 → Γ, (∀ i, γ i ∈ windows x y i) ∧
  let a := fun i => (p x (γ i)).stack (p y (γ i))
  let d := ((u : ℤ_[2]) : ℚ_[2])
  (∀ i, a i ∈ regularLattice integers G ∧
    ∀ b ∈ regularLattice integers G, sumWeil b (regularC d (a i)) ∈ integers) ∧
  ∃ z : integers, (z : ℚ_[2]) = sumWeil (a 0 + a 1) (regularC d (a 2 + a 3)) +
    sumWeil (regularC d (a 0 + a 1)) (a 2 + a 3) ∧ red z = 1

variable {A Ω I : Type*} {U D : Ω → Type*} [Fintype A] [Fintype Ω] [DecidableEq I]
  [∀ o, Fintype (U o)] [∀ o, Fintype (D o)] {r n : ℕ} {τ M B ε : ℝ}
  {T : Sample.Pool A I Bit r (4*r*n) n} {W : Window I U}
  {P : ∀ o, Finset I → Draw I (U o) (D o)} {R : Ω → Reference integers Γ G}
  [∀ o, Finite (R o).space]

/-- The finite vertical comparison of §10.4 over ℤ₂. The unit u, frequency,
moment and mass constants may be fixed first. The cutoff exists for all
sufficiently large n. The lower bound survives arbitrary exceptional pairs
of mass ε and depends on no ambient window or field size. -/
theorem vertical_test_mass (u : ℤ_[2]ˣ) (h : Cutoff r n τ M B)
    (C : Comparison T W P R residue)
    (hl : τ ≤ T.total) (hu : T.total ≤ M) (hb : C.B ≤ B)
    (hd : C.δ ≤ τ/(4*r)) (he : C.e ≤ (τ/(4*r))^2 / (8*B*(M + τ/(4*r))))
    (p : ∀ o, Finset I → D o → Γ → Row red G)
    (windows : ∀ o, Finset I → D o → D o → Fin 4 → Set Γ)
    (good : ∀ o, Finset I → D o → D o → Prop)
    (loss : W.raw (4*r*n) (Window.tested P (fun o J x y => ¬ good o J x y)) ≤ ε)
    (tags : ∀ o, ∀ J ∈ (W.slots o).powersetCard (4*r*n),
      IntegralTags (u : ℤ_[2]) (P o J) (p o J) (R o) (C.tag o))
    (arith : ∀ o, ∀ J ∈ (W.slots o).powersetCard (4*r*n), ∀ t x y,
      (P o J).Hit J t x y → good o J x y →
      ∃ S : Sites Γ, IntegralTransfer (u : ℤ_[2]) (P o J) (p o J) J x y S (windows o J x y)) :
    let L := ((τ/(4*r))^2 / (2*B)) / ((2*r : ℕ) : ℝ)^(4*r*n)
    0 < L ∧ L - ε ≤ W.raw (4*r*n)
      (Window.tested P (fun o J => passes u (p o J) (windows o J))) := by
  obtain ⟨hlow,hm⟩ := h.positive_mass C hl hu hb hd he
  refine ⟨hlow,W.discard _ P hm loss ?_⟩
  intro o J hJ t x y hxy hg
  obtain ⟨S,hs⟩ := arith o J hJ t x y hxy hg
  have ha := ramified (u : ℤ_[2]) u.isUnit
  have hone : red (u : ℤ_[2]) = 1 := red_unit red ha
  exact hxy.test ha ((tags o J hJ).tagged hone) (hs.transfer hone (tags o J hJ) hxy)

end Dyadic
end Nilsson.Goldfeld
end

