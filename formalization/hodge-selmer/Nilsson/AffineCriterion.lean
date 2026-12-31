module

public import Nilsson.AffineDevelop

/-!
Comparison with homology on a one-vertex chain model. Only the degree-two
boundary maps and their two chain identities are supplied. Surjectivity
on two-chains follows from the actual exterior projection. A rational
lift modulo boundaries is sufficient for the integral vertex equation.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine.Edge

variable {I L K : Type*} [DecidableEq I] [Fintype I] [Fintype L] {s : ℕ}

def sectionTop (s : ℕ) (u : I → ℚ) : Exterior I s :=
  ∑ i, u i • graph I s i 0

theorem projection_section (s : ℕ) (u : I → ℚ) :
    projection I s (sectionTop s u) = u := by
  funext j
  simp [sectionTop,map_sum,Finset.sum_apply,projection_graph,mul_ite]

def readAll (x : K → Exterior I s) := fun k => projection I s (x k)

def rationalChain (d : L → I → ℤ) := fun l i => (d l i : ℚ)

/-- Boundaries on two-chains in a one-vertex complex. The top projection
is taken pointwise and so does not need a surjectivity hypothesis. -/
structure Faces (A : L → AffineMap I s) (K : Type*) where
  upper : (K → Exterior I s) →ₗ[ℚ] (L → Exterior I s)
  lower : (K → I → ℚ) →ₗ[ℚ] (L → I → ℚ)
  chain : ∀ x, liftedBoundary A (upper x) = 0
  natural : ∀ x, readAll (upper x) = lower (readAll x)

variable {A : L → AffineMap I s} (B : Faces A K)

def HomologyLift (B : Faces A K) (d : L → I → ℤ) : Prop :=
  ∃ x : L → Exterior I s, liftedBoundary A x = 0 ∧
    readAll x - rationalChain d ∈ LinearMap.range B.lower

omit [DecidableEq I] in
theorem lifted_sub (x y : L → Exterior I s) :
    liftedBoundary A (x-y) = liftedBoundary A x - liftedBoundary A y := by
  simp only [liftedBoundary,Pi.sub_apply,map_sub,Finset.sum_sub_distrib]
  exact sub_sub_sub_comm _ _ _ _

omit [Fintype I] [Fintype L] in
theorem read_sub (x y : L → Exterior I s) : readAll (x-y) = readAll x - readAll y := by
  funext l
  simp [readAll]

theorem adjust_boundary (d : L → I → ℤ) : HomologyLift B d ↔ Liftable A d := by
  constructor
  · rintro ⟨x,hx,y,hy⟩
    let z := B.upper (fun k => sectionTop s (y k))
    have he : readAll z = readAll x - rationalChain d := by
      rw [show z = _ from rfl,B.natural]
      have h : readAll (fun k => sectionTop s (y k)) = y := funext fun _ => projection_section _ _
      rw [h,hy]
    refine ⟨x-z,?_,?_⟩
    · rw [lifted_sub,hx,show liftedBoundary A z = 0 from B.chain _,sub_zero]
    have h : readAll (x-z) = rationalChain d := by rw [read_sub,he,sub_sub_cancel]
    exact fun l i => congrFun (congrFun h l) i
  rintro ⟨x,hx,hp⟩
  have he : readAll x = rationalChain d := funext fun l => funext (hp l)
  exact ⟨x,hx,by rw [he,sub_self]; exact Submodule.zero_mem _⟩

theorem integral_criterion (d : L → I → ℤ) : Balanced A d ↔ HomologyLift B d :=
  (balance_iff A d).trans (adjust_boundary B d).symm

theorem balanced_of_rational_boundary (d : L → I → ℤ)
    (hd : rationalChain d ∈ LinearMap.range B.lower) : Balanced A d := by
  apply (integral_criterion B d).mpr
  refine ⟨0,?_,?_⟩
  · simp [liftedBoundary]
  have h : readAll (0 : L → Exterior I s) = 0 := by funext l; simp [readAll]
  rw [h,zero_sub]
  exact Submodule.neg_mem _ hd

/-- In particular, if any nonzero integral multiple bounds after
rationalization, the original integral chain has a signed realization. -/
theorem balanced_torsion (d : L → I → ℤ) (z : ℤ) (hz : z ≠ 0)
    (hd : rationalChain (z • d) ∈ LinearMap.range B.lower) : Balanced A d :=
  (balance_saturated A d z hz).mp (balanced_of_rational_boundary B _ hd)

theorem realize_class (τ : Fin s → ℝ) (hτ : LinearIndependent ℚ τ)
    (d : L → I → ℤ) (hd : HomologyLift B d) :
    ∃ (Y : L → Formal I s) (c : Segments I s) (T : Finset (Short I (Param s))),
      (∀ l, mass I s (Y l) = d l) ∧
      (∀ e ∈ T, c e ≠ 0 ∧ evaluate τ e.stepLength ≠ 0 ∧
        ∀ i, develop τ e.target i =
          develop τ e.base i + (e.vector i : ℝ) * evaluate τ e.stepLength) ∧
      (∑ e ∈ T, c e • (tangentVertex e.target e.vector - tangentVertex e.base e.vector)) +
      (∑ l, ((A l).transport (Y l) - Y l)) = 0 :=
  nondegenerate_segments τ hτ ((adjust_boundary B _).mp hd)

end Nilsson.Affine.Edge
