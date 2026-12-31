module

public import Nilsson.GoldCochain
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring

/-!
# A common budget for the vertical matching variable

The two candidates being compared can use different exceptional sets of
new zero positions. The reference equations, including the old support
and possible continuity conditions, are fixed before making this choice.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Goldfeld

variable {K : Type*} [Field K] [CharZero K] {O : Subring K} {ρ : O →+* ZMod 2}
variable {Γ G : Type*} [Mul Γ] [Fintype G]

abbrev Cochain (Γ G : Type*) := Γ → G → ZMod 2

/-- Fixed data of the reference sample. A pair of elements of Γ gives
the inertia and Frobenius representatives, in that order. The subgroup
can impose conditions such as continuity and vanishing off support.
Relaxed positions need no split or inert row. -/
structure Reference (O : Subring K) (Γ G : Type*) where
  σ : PermAction Γ G
  η : Γ → O
  κ : Γ → ZMod 2
  split : Set (Γ × Γ)
  coeff : Γ → Γ → ZMod 2
  B : Γ → Γ → ZMod 2
  inert : Set (Γ × Γ)
  allowed : AddSubgroup (Cochain Γ G)

namespace Reference

/-- Homogeneous reference space for the real residual coordinate, including
the zero-inertia condition at the transvection positions. -/
def space (R : Reference O Γ G) : Set (Cochain Γ G) :=
  {a | a ∈ R.allowed ∧ RegularCocycle R.σ a ∧
    (∀ τ F, (τ, F) ∈ R.split → ∀ i, a F i = R.coeff τ F * a τ i) ∧
    ∀ τ F, (τ, F) ∈ R.inert → a τ = 0}

/-- Cochain data before the vertical pair. The alternative at each split
position is local to this candidate. Different candidates need not agree
on which positions have changed. -/
structure Candidate (R : Reference O Γ G) (hρ : Residue ρ) (p : Γ → Row ρ G) : Prop where
  horizontal : Nonempty (Horizontal R.σ R.η p)
  second : Horizontal.Second R.κ p
  allowed_f : (fun γ => (p γ).f) ∈ R.allowed
  allowed_W : (fun γ => (p γ).W hρ) ∈ R.allowed
  split : ∀ τ F, (τ, F) ∈ R.split →
    (∃ s t : O, ρ s = R.coeff τ F ∧ SplitEquations (p τ) (p F) s t ∧
      (p F).H = ρ s * (p τ).H + R.B τ F * (p τ).χ) ∨
    ((p τ).f = 0 ∧ (p F).f = 0 ∧ (p τ).W hρ = 0 ∧ (p F).W hρ = 0)
  inert : ∀ τ F, (τ, F) ∈ R.inert →
    (p τ).f = 0 ∧ (p τ).V hρ = 0 ∧ (p τ).H = (p F).χ

variable {R : Reference O Γ G} {hρ : Residue ρ} {p q : Γ → Row ρ G}

theorem Candidate.split_rows (hp : R.Candidate hρ p) {τ F : Γ}
    (h : (τ,F) ∈ R.split) (i : G) :
    (p F).f i = R.coeff τ F * (p τ).f i ∧
    (p F).W hρ i = R.coeff τ F * (p τ).W hρ i + R.B τ F * (p τ).χ := by
  rcases hp.split τ F h with ⟨s,t,hs,hrow,hh⟩ | ⟨hτ,hF,hτ',hF'⟩
  · rw [← hs]
    exact ⟨hrow.f_row i, hrow.W_row hρ _ hh i⟩
  · have hc : (p τ).χ = 0 := by simp [Row.χ, hτ]
    simp [hτ, hF, hτ', hF', hc]

theorem Candidate.f_mem (hp : R.Candidate hρ p) : (fun γ => (p γ).f) ∈ R.space := by
  obtain ⟨hh⟩ := hp.horizontal
  exact ⟨hp.allowed_f, hh.f_cocycle, fun _ _ ht i => (hp.split_rows ht i).1,
    fun τ F ht => (hp.inert τ F ht).1⟩

/-- Cancellation over a fixed f works at all reference positions at once. -/
theorem Candidate.diff_mem (hp : R.Candidate hρ p) (hq : R.Candidate hρ q)
    (hf : ∀ γ, (p γ).f = (q γ).f) :
    (fun γ => (p γ).W hρ - (q γ).W hρ) ∈ R.space := by
  obtain ⟨hh⟩ := hp.horizontal
  obtain ⟨hk⟩ := hq.horizontal
  have hc (γ : Γ) : (p γ).χ = (q γ).χ := by unfold Row.χ; rw [hf]
  refine ⟨R.allowed.sub_mem hp.allowed_W hq.allowed_W,
    hh.diff_cocycle hk hρ hp.second hq.second hf, ?_, ?_⟩
  · intro τ F ht i
    simp only [Pi.sub_apply, (hp.split_rows ht i).2, (hq.split_rows ht i).2, hc]
    ring
  · intro τ F ht
    obtain ⟨_, hv, hh'⟩ := hp.inert τ F ht
    obtain ⟨_, hv', hk'⟩ := hq.inert τ F ht
    funext i
    simp only [Pi.sub_apply, Row.W, hv, hv', hh', hk', hc, sub_self, Pi.zero_apply]


/-- The containing set includes *all* choices of the newly exceptional
positions, with no bound or synchronization hypothesis on those choices. -/
def matchSet (R : Reference O Γ G) (hρ : Residue ρ) : Set (Cochain Γ G × Cochain Γ G) :=
  {z | ∃ p : Γ → Row ρ G, R.Candidate hρ p ∧
    z = ((fun γ => (p γ).f), fun γ => (p γ).W hρ)}

/-- Fix one representative in each nonempty fiber of the first projection.
Subtract its second component, preserving the first coordinate. -/
private theorem encode {V : Type*} [AddGroup V] (s : Set V) (pairs : Set (V × V))
    (hfst : ∀ z ∈ pairs, z.1 ∈ s)
    (hdiff : ∀ z ∈ pairs, ∀ w ∈ pairs, z.1 = w.1 → z.2 - w.2 ∈ s) :
    Nonempty (↥pairs ↪ (↥s × ↥s)) := by
  classical
  let base : V → V := fun x => if h : ∃ y, (x,y) ∈ pairs then h.choose else 0
  have hb (z : ↥pairs) : (z.val.1, base z.val.1) ∈ pairs := by
    have h : ∃ y, (z.val.1,y) ∈ pairs := ⟨z.val.2, z.property⟩
    simpa only [base, dite_eq_left h] using h.choose_spec
  let f : ↥pairs → ↥s × ↥s := fun z =>
    (⟨z.val.1, hfst z.val z.property⟩,
      ⟨z.val.2 - base z.val.1, hdiff z.val z.property _ (hb z) rfl⟩)
  refine ⟨⟨f, ?_⟩⟩
  intro z w he
  have h₁ : z.val.1 = w.val.1 := congrArg (fun t : ↥s × ↥s => t.1.val) he
  have h₂ : z.val.2 - base z.val.1 = w.val.2 - base w.val.1 :=
    congrArg (fun t : ↥s × ↥s => t.2.val) he
  rw [h₁] at h₂
  exact Subtype.ext (Prod.ext h₁ (sub_left_inj.mp h₂))

theorem embedding (R : Reference O Γ G) (hρ : Residue ρ) :
    Nonempty (↥(R.matchSet hρ) ↪ (↥R.space × ↥R.space)) := by
  apply encode
  · rintro _ ⟨p,hp,rfl⟩
    exact hp.f_mem
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ hf
    exact hp.diff_mem hq (congrFun hf)

/-- Reference budget. If the homogeneous reference space is finite, then
the entire set of matching cochains is finite of size at most its square. -/
theorem budget (R : Reference O Γ G) (hρ : Residue ρ) [Finite R.space] :
    Finite (R.matchSet hρ) ∧ Nat.card (R.matchSet hρ) ≤ Nat.card R.space ^ 2 := by
  obtain ⟨e⟩ := R.embedding hρ
  refine ⟨Finite.of_injective e e.injective, ?_⟩
  simpa only [Nat.card_prod, pow_two] using Nat.card_le_card_of_injective e e.injective

end Reference
end Nilsson.Goldfeld
end

