module

public import Nilsson.GoldDraw
public import Nilsson.GoldSpan
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# From a successful vertical draw to four separated test positions

This links the weighted mass estimate, the S7 reference budget, the
two-color propagation and the four-corner integral test. The external
arithmetic and comparison assumptions are grouped by their role.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Goldfeld
open Finset

private theorem positive_term {A : Type*} {s : Finset A} {f : A → ℝ}
    (h : 0 < ∑ i ∈ s, f i) : ∃ i ∈ s, 0 < f i := by
  by_contra! h'
  exact h.not_ge (sum_nonpos h')

namespace Draw

variable {I U D : Type*} {P : Draw I U D}

/-- Two successful conditional draws with identical chosen tag and both
colors represented among the changed edges. -/
structure Hit (P : Draw I U D) (J : Finset I) (t : U) (x y : D) : Prop where
  first : P.select x = some t
  second : P.select y = some t
  left : 0 < P.prob x
  right : 0 < P.prob y
  change : P.toggles x y J

private theorem selected_of_pos {t : U} {x : D} (h : 0 < P.selected t x) :
    P.select x = some t ∧ 0 < P.prob x := by
  unfold selected at h
  split at h
  · exact ⟨by assumption, h⟩
  · exact (lt_irrefl _ h).elim

theorem hit_of_pos [Fintype D] {J : Finset I} {t : U} (h : 0 < P.pair J t) :
    ∃ x y, P.Hit J t x y := by
  obtain ⟨x, _, hx⟩ := positive_term h
  have ht := pos_of_mul_pos_right hx (P.selected_nonneg t x)
  obtain ⟨sh, ph⟩ := selected_of_pos (pos_of_mul_pos_left hx ht.le)
  obtain ⟨y, _, hy⟩ := positive_term ht
  split at hy
  · obtain ⟨sk, pk⟩ := selected_of_pos hy
    exact ⟨x, y, sh, sk, ph, pk, by assumption⟩
  · exact (lt_irrefl _ hy).elim

end Draw

namespace Window
variable {Ω I : Type*} {U D : Ω → Type*} [Fintype Ω] [∀ o, Fintype (U o)]
  [∀ o, Fintype (D o)] {W : Window I U} {k : ℕ}
  {P : ∀ o, Finset I → Draw I (U o) (D o)}

theorem hit_of_pos (h : 0 < W.raw k (twoDraws P)) :
    ∃ o J t x y, J ∈ (W.slots o).powersetCard k ∧ 0 < W.μ o ∧ (P o J).Hit J t x y := by
  obtain ⟨o, _, ho⟩ := positive_term h
  obtain ⟨t, _, ht⟩ := positive_term ho
  obtain ⟨J, hJ, hp⟩ := positive_term ht
  have hμ := pos_of_mul_pos_left hp ((P o J).pair_nonneg J t)
  have he := pos_of_mul_pos_right hp hμ.le
  obtain ⟨x,y,hxy⟩ := Draw.hit_of_pos he
  exact ⟨o,J,t,x,y,hJ,pos_of_mul_pos_left hμ (by positivity),hxy⟩

end Window


variable {K : Type*} [Field K] [CharZero K] {O : Subring K} {ρ : O →+* ZMod 2}
  {Γ G : Type*} [Mul Γ] [Fintype G] {hρ : Residue ρ} {u : K}
  {I U D : Type*} {P : Draw I U D}

/-- The values tagged by a success are its actual cochains. -/
def Tagged (P : Draw I U D) (p : D → Γ → Row ρ G) (R : Reference O Γ G)
    (enc : U ↪ ↥(R.matchSet hρ)) : Prop :=
  ∀ x t, P.select x = some t → R.Candidate hρ (p x) ∧
    (enc t).val = ((fun γ => (p x γ).f), fun γ => (p x γ).W hρ)

/-- Arithmetic data at the two draws. The color condition on retained
toggles is deduced from the draw, not assumed in the local rows. -/
structure Transfer (P : Draw I U D) (p : D → Γ → Row ρ G) (J : Finset I)
    (x y : D) (S : Sites Γ) (windows : Fin 4 → Set Γ) : Prop where
  control : S.EdgeControl
  support : (fun γ => (p x γ).χ) ∈ S.support
  supportH : (fun γ => (p x γ).H + (p y γ).H) ∈ S.support
  old : ∀ b : Bit, ∃ t ∈ S.large, (p x t.1).χ = b
  rows : S.LocalRows (fun γ => (p x γ).χ) (fun γ => (p x γ).H) (fun γ => (p y γ).H)
  changed : ∀ i ∈ J, P.edge y i ≠ P.edge x i →
    ∃ τ F, (τ,F) ∈ S.toggled ∧ (p x τ).H = P.color x i
  freq : ∀ i, ∀ t ∈ S.large, ∃ γ ∈ windows i,
    ((p x γ).χ, (p x γ).H + (p y γ).H) = ((p x t.1).χ, (p x t.1).H + (p y t.1).H)

/-- The successful pair gives a four-corner integral split test. -/
theorem Draw.Hit.test {J : Finset I} {t : U} {x y : D} {p : D → Γ → Row ρ G}
    {R : Reference O Γ G} {enc : U ↪ ↥(R.matchSet hρ)} {S : Sites Γ}
    {windows : Fin 4 → Set Γ}
    (h : P.Hit J t x y) (hu : Ramified O u) (tag : Tagged P p R enc)
    (ht : Transfer P p J x y S windows) :
    ∃ γ : Fin 4 → Γ, (∀ i, γ i ∈ windows i) ∧
    let a := fun i => (p x (γ i)).stack (p y (γ i))
    (∀ i, a i ∈ regularLattice O G ∧
      ∀ b ∈ regularLattice O G, sumWeil b (regularC u (a i)) ∈ O) ∧
    ∃ z : O, (z : K) = sumWeil (a 0 + a 1) (regularC u (a 2 + a 3)) +
      sumWeil (regularC u (a 0 + a 1)) (a 2 + a 3) ∧ ρ z = 1 := by
  obtain ⟨px, ex⟩ := tag x t h.first
  obtain ⟨py, ey⟩ := tag y t h.second
  have he := Prod.mk.inj (ex.symm.trans ey)
  let m : Γ → Matched hρ G := fun γ =>
    ⟨p x γ, p y γ, congrFun he.1 γ, congrFun he.2 γ⟩
  have colors (b : Bit) : ∃ τ F, (τ,F) ∈ S.toggled ∧ (p x τ).H = b := by
    obtain ⟨i,hi,hb,hd⟩ := h.change b
    obtain ⟨τ,F,hs,hc⟩ := ht.changed i hi hd
    exact ⟨τ,F,hs,hc.trans hb⟩
  have hret : Retained S m :=
    ⟨⟨R.σ, R.η, px.horizontal⟩, ⟨R.κ, px.second, py.second⟩, ht.support, ht.supportH,
      ht.old, ⟨ht.rows,colors⟩⟩
  exact separated_square hret ht.control hu windows ht.freq

end Nilsson.Goldfeld
end

