module

public import Nilsson.WaveComparison

/-! Conditional prop:kahler. Input comparison data concern cycles and
classes in the quotient alone. No Lefschetz structure on the quotient
and no choice of harmonic representatives are requested. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wave
open Module LinearMap
variable {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]

def classesIn (D : End ℝ V) (G : Submodule ℝ V) :=
  (G.comap (ker D).subtype).map (cls D)

theorem cycle_invariant {D : End ℝ V} {X : Axis V} (h : Step X D) (u : ker D) :
    X.E u ∈ ker D := by
  apply mem_ker.mpr
  rw [← mul_apply_eq_comp,h.comm.eq,mul_apply_eq_comp,mem_ker.mp u.2,map_zero]

/-- Comparison from geometric cohomology to the star complex as in
prop:comparison, and the normalization of the pairing in eq:pair. -/
structure StarComparison (d : ℕ) (H : ℕ → ℕ → Submodule ℝ U)
    (N L : End ℝ U) (τ : Pairing U) (X Y : Axis V) (ψ : Pairing V) (D : End ℝ V) where
  f : U ≃ₗ[ℝ] Cohomology D
  cell : ∀ p q x, x ∈ H p q ↔ f x ∈ classesIn D (X.G ((p:ℤ)-q)) ⊓
    classesIn D (Y.G ((d:ℤ)-p-q))
  wave : ∀ x (u : ker D), f x = cls D u →
    ∀ hu : X.E u ∈ ker D, f (N x) = cls D ⟨X.E u,hu⟩
  cup : ∀ x (u : ker D), f x = cls D u →
    ∀ hu : Y.E u ∈ ker D, f (L x) = cls D ⟨Y.E u,hu⟩
  bracket : Pairing (Cohomology D)
  sign : ∀ p q, p+q ≤ d → ∀ x ∈ H p q, ∀ y ∈ H (d-p) (d-q), ∀ u v : ker D,
    f x = cls D u → f y = cls D v → ψ u v = (-1:ℝ)^q * bracket (f x) (f y)
  pair : ∀ p q, q ≤ p → p+q ≤ d → ∀ x ∈ H p q, ∀ y ∈ H (d-p) (d-q),
    τ x y = (-1:ℝ)^((p-q)*(p-q-1)/2) * bracket (f x) (f y)

variable {d : ℕ} {H : ℕ → ℕ → Submodule ℝ U} {N L : End ℝ U} {τ : Pairing U}
variable {X Y : Axis V} {ψ : Pairing V} {D : End ℝ V}

def StarComparison.on_classes (c : StarComparison d H N L τ X Y ψ D)
    (dx : Step X D) (dy : Step Y D) {Z W : Axis (Cohomology D)}
    {φ : Pairing (Cohomology D)} (hx : Induced D X Z) (hy : Induced D Y W)
    (ha : ∀ u v : ker D, φ (cls D u) (cls D v) = ψ u v) :
    Comparison d H N L τ Z W φ where
  f := c.f
  cell p q x := by rw [hx.grades,hy.grades]; exact c.cell p q x
  wave x := by
    obtain ⟨u,eu⟩ := cls_surj D (c.f x)
    rw [← eu,hx.action u (cycle_invariant dx u)]
    exact c.wave _ _ eu.symm _
  cup x := by
    obtain ⟨u,eu⟩ := cls_surj D (c.f x)
    rw [← eu,hy.action u (cycle_invariant dy u)]
    exact c.cup _ _ eu.symm _
  bracket := c.bracket
  sign p q h x hp y hq := by
    obtain ⟨u,eu⟩ := cls_surj D (c.f x)
    obtain ⟨v,ev⟩ := cls_surj D (c.f y)
    exact (congrArg₂ (fun a b => φ a b) eu.symm ev.symm).trans
      ((ha u v).trans (c.sign p q h x hp y hq u v eu.symm ev.symm))
  pair := c.pair

/-- All three conclusions of th:hl from the polarized two-axis cochain
data and the star comparison. This is the linear passage in prop:kahler. -/
theorem kahler [FiniteDimensional ℝ V] (a : Along X Y) (b : Along Y X)
    (hx : Compatible X ψ) (hy : Compatible Y ψ) (hs : Separates ψ)
    (hp : Polarized X Y ψ) (dx : Step X D) (dy : Step Y D) (sq : D*D = 0)
    (skew : ∀ x y, ψ (D x) y = -ψ x (D y))
    (c : StarComparison d H N L τ X Y ψ D) : Conclusions d H N L τ := by
  obtain ⟨Z,W,φ,hz,hw,ha,az,aw,_,_,_,_,pos⟩ :=
    two_lefschetz a b hx hy hs hp dx dy sq skew
  exact (c.on_classes dx dy hz hw ha).conclusions az aw pos

end Nilsson.Wave
