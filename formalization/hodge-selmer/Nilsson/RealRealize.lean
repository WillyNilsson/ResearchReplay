module

public import Nilsson.RealCompact

/-!
# Simultaneous realization from the finite polynomial models

The spaces, compact group factors and contraction labels can be
arbitrary sets. Existence uses the finite polynomial data. Uniqueness
uses finite orbit restrictions and polynomial separation.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Compact

open RealBounds

variable {K I T L : Type*} [Field K] [CharZero K] {G : Tests.System K}
    {X : I → Type*} [∀ i, TopologicalSpace (X i)]
    {H : L → Type*} [∀ l, TopologicalSpace (H l)]

structure Model (G : Tests.System K) where
  Y : Type
  A : Type
  P : Type
  R : Type
  ι : Type
  [ringA : CommRing A]
  [algA : Algebra ℚ A]
  [ringP : CommRing P]
  [algP : Algebra ℝ P]
  [ringR : CommRing R]
  [algR : Algebra ℝ R]
  C : Presentation A P ι
  origin : A →+* testAlgebra G
  D : Reynolds P R
  ev : Y → R →ₐ[ℝ] ℝ

attribute [local instance] Model.ringA Model.algA Model.ringP Model.algP Model.ringR Model.algR

variable (χ : testAlgebra G →+* ℝ) (z : T → testAlgebra G)
    (Q : Constraints X T (χ ∘ z))

/-- The extension from a finite tuple can give arbitrary values to
unused coordinates. Only the equations in F are registered. -/
structure Chart (F : Finset T) (M : Model G) where
  lift : M.Y → ∀ i, X i
  encode : ∀ t ∈ F, ∃ a : M.A, M.origin a = z t ∧
    ∀ y, Q.q t (lift y) = M.ev y (M.D.incl (M.C.model a))
  ns : Certificates M.ev
  squares : M.D.Decomposes M.origin M.C

theorem exists_model (roots : ∀ r : K, ∃ t, t*t = r)
    (charts : ∀ F, ∃ M, Nonempty (Chart χ z Q F M)) :
    ∃ x, ∀ t, Q.q t x = χ (z t) := by
  apply Q.simultaneous
  intro F
  obtain ⟨M,⟨B⟩⟩ := charts F
  obtain ⟨y,hy⟩ := M.D.finite M.ev M.origin M.C roots χ B.squares B.ns
  refine ⟨B.lift y,fun t ht => ?_⟩
  obtain ⟨a,ha,he⟩ := B.encode t ht
  rw [he,hy,ha]
  rfl

variable (act : (∀ l, H l) → (∀ i, X i) → ∀ i, X i)

/-- A finite projection, equivariant for the compact group action.
The separation field is a polynomial approximation input on the
two compact orbits. Bounds are the order inequalities for averages. -/
structure Restriction (F : Finset I) (M : Model G) where
  project : (∀ i, X i) → M.Y
  detects : ∀ x y, project x = project y → ∀ i ∈ F, x i = y i
  records : ∀ a : M.A, ∃ t : T,
    ∀ x, M.ev (project x) (M.D.incl (M.C.model a)) = Q.q t x
  move : (∀ l, H l) → M.Y → M.Y
  commutes : ∀ k x, project (act k x) = move k (project x)
  separate : ∀ x y, y ∉ Set.range (fun k => move k x) → ∃ f : M.R,
    (∀ k, M.ev (move k x) f ≤ 0) ∧ (∀ k, 1 ≤ M.ev (move k y) f)
  bounds : ∀ x f a, ((∀ k, M.ev (move k x) f ≤ a) →
    M.D.characterAt M.ev x (M.D.av f) ≤ a) ∧
    ((∀ k, a ≤ M.ev (move k x) f) → a ≤ M.D.characterAt M.ev x (M.D.av f))

theorem uniqueness [∀ l, CompactSpace (H l)] [∀ i, T2Space (X i)]
    (cont : ∀ x i, Continuous fun k => act k x i)
    (charts : ∀ F, ∃ M, Nonempty (Restriction χ z Q act F M))
    (x y : ∀ i, X i) (same : ∀ t, Q.q t x = Q.q t y) :
    ∃ k, act k x = y := by
  apply isometry act x y (cont x)
  intro F
  obtain ⟨M,⟨B⟩⟩ := charts F
  let O := fun u => Set.range (fun k => B.move k u)
  have he (a : M.A) : M.ev (B.project x) (M.D.incl (M.C.model a)) =
      M.ev (B.project y) (M.D.incl (M.C.model a)) := by
    obtain ⟨t,ht⟩ := B.records a
    rw [ht,ht,same]
  have ho : B.project y ∈ O (B.project x) := by
    apply M.D.orbit M.ev M.C O _ _ _ _ he
    · intro u v hn
      obtain ⟨f,hu,hv⟩ := B.separate _ _ hn
      exact ⟨f,Set.forall_mem_range.mpr hu,Set.forall_mem_range.mpr hv⟩
    · intro u f a
      exact ⟨fun h => (B.bounds u f a).1 (fun k => h _ ⟨k,rfl⟩),
        fun h => (B.bounds u f a).2 (fun k => h _ ⟨k,rfl⟩)⟩
  obtain ⟨k,hk⟩ := ho
  exact ⟨k,B.detects _ _ ((B.commutes k x).trans hk)⟩

theorem realize [∀ l, CompactSpace (H l)] [∀ i, T2Space (X i)]
    (roots : ∀ r : K, ∃ t, t*t = r)
    (cont : ∀ x i, Continuous fun k => act k x i)
    (charts : ∀ F, ∃ M, Nonempty (Chart χ z Q F M))
    (restrictions : ∀ F, ∃ M, Nonempty (Restriction χ z Q act F M)) :
    ∃ x, (∀ t, Q.q t x = χ (z t)) ∧ ∀ y, (∀ t, Q.q t y = χ (z t)) → ∃ k, act k x = y := by
  obtain ⟨x,hx⟩ := exists_model χ z Q roots charts
  exact ⟨x,hx,fun y hy => uniqueness χ z Q act cont restrictions x y
    (fun t => (hx t).trans (hy t).symm)⟩

/-- Corollary open. The word carrying the difference has a definite
form on its real model, and its self-pairing is a contraction. -/
theorem open_identity {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (x : ∀ i, X i) (hx : ∀ t, Q.q t x = χ (z t))
    (b : V →ₗ[ℤ] V →ₗ[ℤ] K) (g : W → W → ℝ) (definite : ∀ w, g w w = 0 → w = 0)
    (u : V) (w : (∀ i, X i) → W)
    (norm : ∃ t, (z t).val = b u u ∧ ∀ y, Q.q t y = g (w y) (w y))
    (h : u = 0) : w x = 0 := by
  obtain ⟨t,ht,he⟩ := norm
  have hz : z t = 0 := Subtype.ext (by rw [ht,h,map_zero]; rfl)
  apply definite
  rw [← he,hx,hz,map_zero]

end Nilsson.Compact

#print axioms Nilsson.Compact.realize
#print axioms Nilsson.Compact.open_identity
