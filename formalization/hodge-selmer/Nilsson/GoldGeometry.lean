module

public import Nilsson.GoldLocal
public import Nilsson.GoldStage
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Integral CM inputs for the vertical comparison

The candidate and retained-pair hypotheses are obtained from the integral
cocycle and boundary formulas. At a changed split position the twisting
factor differs between the two samples, whereas α and v are common.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Goldfeld

variable {K : Type*} [Field K] [CharZero K] {O : Subring K} {ρ : O →+* ZMod 2}
  {Γ G : Type*} [Mul Γ] [Fintype G] [Nonempty G] {hρ : Residue ρ} {u : O}
  {R : Reference O Γ G} {p q : Γ → Row ρ G}

/-- Inputs at the reference sample, with separate exceptions allowed for
each candidate. The action and the twisting factors can vary by sample,
subject to the specified reductions at common positions. -/
structure IntegralCandidate (u : O) (R : Reference O Γ G) (hρ : Residue ρ)
    (p : Γ → Row ρ G) : Prop where
  action : ∃ c v, CMAction u R.σ R.η c v p ∧ ρ ∘ v = R.κ
  allowed_f : (fun γ => (p γ).f) ∈ R.allowed
  allowed_W : (fun γ => (p γ).W hρ) ∈ R.allowed
  split : ∀ τ F, (τ, F) ∈ R.split →
    (∃ α w ε : O, Boundary u α (2*w) ε (p τ) (p F) ∧ (ρ w = 0 ∨ Subsingleton G) ∧
      ρ ε + ρ α = R.coeff τ F ∧ ρ w = R.B τ F) ∨
    ((p τ).f = 0 ∧ (p F).f = 0 ∧ (p τ).W hρ = 0 ∧ (p F).W hρ = 0)
  inert : ∀ τ F, (τ, F) ∈ R.inert →
    ∃ α v ε : O, Boundary u α v ε (p τ) (p F) ∧ ρ v = 1 ∧ Subsingleton G

theorem IntegralCandidate.candidate (h : IntegralCandidate u R hρ p) (hu : ρ u = 1) :
    R.Candidate hρ p := by
  obtain ⟨c,v,ha,hv⟩ := h.action
  refine ⟨⟨ha.horizontal⟩, ?_, h.allowed_f, h.allowed_W, ?_, ?_⟩
  · rw [← hv]
    exact ha.differential
  · intro τ F ht
    rcases h.split τ F ht with ⟨α,w,ε,hb,hw,he,hB⟩ | hz
    · obtain ⟨s,t,hs,hh,hj⟩ := hb.split_rows hw
      exact Or.inl ⟨s,t,hs.trans he,hh,by rw [← hB]; exact hj⟩
    · exact Or.inr hz
  · intro τ F ht
    obtain ⟨α,v,ε,hb,hv,hs⟩ := h.inert τ F ht
    exact hb.inert_rows hu hv hs hρ

/-- Boundary equations on the two samples together. At a toggle only the
first inertia coordinate of the first sample is required to be zero.
Equality of the full cochains f transfers this to the other sample. -/
structure Geometry (u : O) (S : Sites Γ) (p q : Γ → Row ρ G) : Prop where
  large : ∀ τ F, (τ,F) ∈ S.large →
    ∃ α w ε : O, Boundary u α (2*w) ε (p τ) (p F) ∧
      Boundary u α (2*w) ε (q τ) (q F) ∧
      (ρ w = 0 ∨ Subsingleton G) ∧ ρ ε + ρ α = S.r τ F
  inert : ∀ τ F, (τ,F) ∈ S.inert →
    ∃ α v ε ε' : O, Boundary u α v ε (p τ) (p F) ∧ Boundary u α v ε' (q τ) (q F) ∧
      ρ v = 1 ∧ Subsingleton G
  toggle : ∀ τ F, (τ,F) ∈ S.toggled →
    (p τ).f = 0 ∧ ∃ α w ε ε' : O, Boundary u α (2*w) ε (p τ) (p F) ∧
      Boundary u α (2*w) ε' (q τ) (q F) ∧ (ρ w = 0 ∨ Subsingleton G) ∧
      ρ ε + ρ α = S.r τ F ∧ ρ ε' + ρ α = S.r τ F + 1

omit [CharZero K] [Nonempty G] in
theorem SplitEquations.augmentation {x y : Row ρ G} {s t : O}
    (h : SplitEquations x y s t) : y.χ = ρ s * x.χ := by
  simp only [Row.χ, h.f_row, Finset.mul_sum]

omit [Mul Γ] in
theorem Geometry.rows {S : Sites Γ} (h : Geometry u S p q) (hr : Residue ρ)
    (hu : ρ u = 1) (hf : ∀ γ, (p γ).f = (q γ).f) :
    S.LocalRows (fun γ => (p γ).χ) (fun γ => (p γ).H) (fun γ => (q γ).H) := by
  have hc (γ : Γ) : (p γ).χ = (q γ).χ := by unfold Row.χ; rw [hf]
  constructor
  · intro τ F ht
    obtain ⟨α,w,ε,hp,hq,hw,he⟩ := h.large τ F ht
    obtain ⟨_,_,es,sp,hh⟩ := hp.split_rows hw
    obtain ⟨_,_,et,_,hk⟩ := hq.split_rows hw
    refine ⟨?_, ρ w, ?_, ?_⟩
    · rw [sp.augmentation, es, he]
    · rw [hh, es, he]
    · rw [hk, et, he, hc]
  · intro τ F ht
    obtain ⟨α,v,ε,ε',hp,hq,hv,ht⟩ := h.inert τ F ht
    obtain ⟨hz,_,hh⟩ := hp.inert_rows hu hv ht hr
    exact ⟨by simp [Row.χ, hz], hh, (hq.inert_rows hu hv ht hr).2.2.trans (hc F).symm⟩
  · intro τ F ht
    obtain ⟨hz,α,w,ε,ε',hp,hq,hw,he,he'⟩ := h.toggle τ F ht
    obtain ⟨_,_,es,sp,hh⟩ := hp.split_rows hw
    obtain ⟨_,_,et,_,hk⟩ := hq.split_rows hw
    have hz' : (p τ).χ = 0 := by simp [Row.χ, hz]
    refine ⟨hz', ?_, ?_, ?_⟩
    · rw [sp.augmentation, hz', mul_zero]
    · rw [hh, es, he, hz', mul_zero, add_zero]
    · rw [hk, et, he', ← hc, hz', mul_zero, add_zero]


variable {I U D : Type*} {P : Draw I U D}

/-- The tagged cochains are represented by integral CM data. -/
def IntegralTags (u : O) (P : Draw I U D) (p : D → Γ → Row ρ G) (R : Reference O Γ G)
    (enc : U ↪ ↥(R.matchSet hρ)) : Prop :=
  ∀ x t, P.select x = some t → IntegralCandidate u R hρ (p x) ∧
    (enc t).val = ((fun γ => (p x γ).f), fun γ => (p x γ).W hρ)

theorem IntegralTags.tagged {p : D → Γ → Row ρ G} {enc : U ↪ ↥(R.matchSet hρ)}
    (h : IntegralTags u P p R enc) (hu : ρ u = 1) :
    Tagged P p R enc := by
  intro x t hx
  obtain ⟨hp, ht⟩ := h x t hx
  exact ⟨hp.candidate hu, ht⟩

/-- Arithmetic transfer stated with the actual integral boundary equations.
In particular no binary local rows for H or V are assumed. -/
structure IntegralTransfer (u : O) (P : Draw I U D) (p : D → Γ → Row ρ G) (J : Finset I)
    (x y : D) (S : Sites Γ) (windows : Fin 4 → Set Γ) : Prop where
  control : S.EdgeControl
  support : (fun γ => (p x γ).χ) ∈ S.support
  supportH : (fun γ => (p x γ).H + (p y γ).H) ∈ S.support
  old : ∀ b : Bit, ∃ t ∈ S.large, (p x t.1).χ = b
  geometry : Geometry u S (p x) (p y)
  changed : ∀ i ∈ J, P.edge y i ≠ P.edge x i →
    ∃ τ F, (τ,F) ∈ S.toggled ∧ (p x τ).H = P.color x i
  freq : ∀ i, ∀ t ∈ S.large, ∃ γ ∈ windows i,
    ((p x γ).χ, (p x γ).H + (p y γ).H) = ((p x t.1).χ, (p x t.1).H + (p y t.1).H)

theorem IntegralTransfer.transfer {p : D → Γ → Row ρ G} {enc : U ↪ ↥(R.matchSet hρ)}
    {J : Finset I} {x y : D} {t : U} {S : Sites Γ} {windows : Fin 4 → Set Γ}
    (h : IntegralTransfer u P p J x y S windows) (hu : ρ u = 1)
    (tags : IntegralTags u P p R enc) (hit : P.Hit J t x y) :
    Transfer P p J x y S windows := by
  have he := Prod.mk.inj ((tags x t hit.first).2.symm.trans (tags y t hit.second).2)
  exact ⟨h.control, h.support, h.supportH, h.old, h.geometry.rows hρ hu (congrFun he.1),
    h.changed, h.freq⟩


namespace Comparison

variable {A Ω : Type*} {Tags Samples : Ω → Type*}
  [Fintype A] [Fintype Ω] [DecidableEq I] [∀ o, Fintype (Tags o)]
  [∀ o, Fintype (Samples o)] {r k n : ℕ}
  {T : Sample.Pool A I Bit r k n} {W : Window I Tags}
  {draw : ∀ o, Finset I → Draw I (Tags o) (Samples o)}
  {ref : Ω → Reference O Γ G} [∀ o, Finite (ref o).space]
  (C : Comparison T W draw ref hρ)

/-- The four-corner theorem starting with integral local formulas and
the finite comparison. All cochain identities, the reference budget,
the two-color argument and the odd polar are conclusions of this chain. -/
theorem integral_test (hs : 0 < C.saving) (hu : Ramified O (u : K))
    (rows : ∀ o, Finset I → Samples o → Γ → Row ρ G)
    (windows : ∀ o, Finset I → Samples o → Samples o → Fin 4 → Set Γ)
    (tags : ∀ o, ∀ J ∈ (W.slots o).powersetCard k,
      IntegralTags u (draw o J) (rows o J) (ref o) (C.tag o))
    (arith : ∀ o, ∀ J ∈ (W.slots o).powersetCard k, ∀ t x y, (draw o J).Hit J t x y →
      ∃ S : Sites Γ, IntegralTransfer u (draw o J) (rows o J) J x y S (windows o J x y)) :
    ∃ o J t x y, J ∈ (W.slots o).powersetCard k ∧ 0 < W.μ o ∧ (draw o J).Hit J t x y ∧
    ∃ γ : Fin 4 → Γ, (∀ i, γ i ∈ windows o J x y i) ∧
    let a := fun i => (rows o J x (γ i)).stack (rows o J y (γ i))
    (∀ i, a i ∈ regularLattice O G ∧
      ∀ b ∈ regularLattice O G, sumWeil b (regularC (u : K) (a i)) ∈ O) ∧
    ∃ z : O, (z : K) = sumWeil (a 0 + a 1) (regularC (u : K) (a 2 + a 3)) +
      sumWeil (regularC (u : K) (a 0 + a 1)) (a 2 + a 3) ∧ ρ z = 1 := by
  have hunit : ρ u = 1 := red_unit ρ hu
  refine C.square_test hs hu rows windows (fun o J hJ => (tags o J hJ).tagged hunit) ?_
  intro o J hJ t x y hit
  obtain ⟨S,hi⟩ := arith o J hJ t x y hit
  exact ⟨S, hi.transfer hunit (tags o J hJ) hit⟩

end Comparison
end Nilsson.Goldfeld
end

