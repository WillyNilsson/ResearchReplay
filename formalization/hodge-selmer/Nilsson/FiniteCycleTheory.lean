module

public import Nilsson.FiniteCycleGroup
public import Nilsson.FiniteCycleLaplace

/-! # The common asymptotic and both growth criteria -/

@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle

open Filter Real MeasureTheory
open scoped Topology

/-- Two forms of the compact group input. In the finite case the
dimension is zero and only a trace bound and the moment identity are
needed. The chart case includes the local Taylor and integration data. -/
inductive Model (b : ℕ) (c : ℕ → ℕ) : ℕ → Prop
  | finite (G : Type) [Fintype G] (χ : G → ℝ) (hb : 0 < b)
      (bound : ∀ g, |χ g| ≤ b) (id : ∃ g, χ g = b)
      (trace : ∀ a : ℕ, (c (2*a):ℝ) = (∑ g, χ g^(2*a))/(Fintype.card G:ℝ)) :
      Model b c 0
  | charts (h : ℕ) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
      (data : Charts μ b c h) : Model b c h

theorem Model.leading {b : ℕ} {c : ℕ → ℕ} {h : ℕ} (H : Model b c h) : Leading b c h := by
  cases H with
  | finite G χ hb bound id trace => exact finite_group χ hb bound id trace
  | charts h Ω μ data => exact data.leading

variable {X : Type*} {F : Family X}

/-- Input (last) and the self-dual complementary numerical object
with common Betti number and tensor invariants. -/
structure Geometry (F : Family X) where
  b : X → ℕ → ℕ
  c : X → ℕ → ℕ → ℕ
  h : X → ℕ → ℕ
  q : X → ℕ → ℕ
  bQ : X → ℕ
  cQ : X → ℕ → ℕ
  full : ∀ x, 2 ≤ F.dim x → ∀ d, F.Admissible x d → Model (b x d) (c x d) (h x d)
  part : ∀ x, 2 ≤ F.dim x → ∀ d, F.Admissible x d →
    (bQ x = 0 ∧ q x d = 0) ∨ Model (bQ x) (cQ x) (q x d)
  last : ∀ x, 2 ≤ F.dim x → ∀ d, F.Admissible x d →
    (h x d:ℝ) = g (F.dim x-1) ((F.v x d:ℝ)+F.s x) + q x d
  defect : ∀ x, 2 ≤ F.dim x → ∀ d, F.Admissible x d → (F.B x ↔ F.s x = 0)

namespace Geometry

variable (A : Geometry F)

def moments : Moments F where
  b := A.b
  c := A.c
  h := A.h
  q := A.q
  bQ := A.bQ
  cQ := A.cQ
  full := fun x hx d hd => (A.full x hx d hd).leading
  part := fun x hx d hd => (A.part x hx d hd).imp_right Model.leading
  last := A.last
  defect := A.defect

theorem growth (x : X) (hx : 2 ≤ F.dim x) :
    ∃ C : ℕ, ∀ d, F.Admissible x d →
      (F.B x ↔ F.s x = 0) ∧
      Exponent (A.b x d) (A.c x d) (g (F.dim x-1) ((F.v x d:ℝ)+F.s x) + C) ∧
      ∃ k : ℝ, 0 < k ∧ Tendsto (ratio (A.b x d) (A.c x d)
        (g (F.dim x-1) ((F.v x d:ℝ)+F.s x) + C)) atTop (𝓝 k) := by
  refine ⟨A.moments.constant x,fun d hd => ⟨A.defect x hx d hd, A.moments.answer x hx d hd,?_⟩⟩
  have H := (A.full x hx d hd).leading
  have he := tendsto_nhds_unique H.exponent (A.moments.answer x hx d hd)
  rw [← he]
  exact H.2

theorem liminf_test (x : X) (hx : 2 ≤ F.dim x) {l : Filter ℕ} [l.NeBot]
    (hv : Tendsto (F.v x) l atTop) (ha : ∀ᶠ d in l, F.Admissible x d)
    (D : ℕ → ℝ) (hD : ∀ᶠ d in l, Exponent (A.b x d) (A.c x d) (D d)) :
    F.B x ↔ liminf (fun d => (D d - g (F.dim x-1) (F.v x d))/F.v x d) l < 1 := by
  obtain ⟨d,hd⟩ := ha.exists
  rw [(A.moments.limit x hx hv ha D hD).liminf_eq,A.defect x hx d hd]
  exact_mod_cast (show F.s x = 0 ↔ F.s x < 1 by omega)

end Geometry
end Nilsson.FiniteCycle

#print axioms Nilsson.FiniteCycle.Model.leading
#print axioms Nilsson.FiniteCycle.Geometry.growth
#print axioms Nilsson.FiniteCycle.Geometry.liminf_test
