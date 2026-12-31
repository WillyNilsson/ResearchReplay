module

public import Nilsson.FourMainIdeal
public import Nilsson.FourMainForms
public import Nilsson.FourMainVolume
public import Mathlib.Tactic.FinCases

/-! # Eliminating the diagram action on each projected ideal -/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain.Ideal

open Module

universe u
variable {G K I : Type*} [Group G] [Field K] {T : Column.{_,_,u} G K}
  {A : Ideal T} {C : CM G K I} {X Y : Column.{_,_,u} G K}

def Lie (A : Ideal T) (a : A.J ≃ₗ[K] A.J) : Prop :=
  ∀ x y, a (A.bracket x y) = A.bracket (a x) (a y)

def Occurs.Twist (e : A.Occurs X) (a : A.J ≃ₗ[K] A.J) (f : X.V ≃ₗ[K] X.V) : Prop :=
  ∀ x v, f (e.ρ x v) = e.ρ (a x) (f v)

/-- In type A we can avoid the diagram classification by rescaling
the action on the standard module to determinant one. -/
theorem Occurs.special [IsAlgClosed K] (e : A.Occurs X) (g : G) :
    ∃ f : X.V ≃ₗ[K] X.V, e.Twist (A.adjoint g) f ∧ LinearEquiv.det f = 1 := by
  let d := LinearEquiv.det (X.act g)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq ((d⁻¹:Kˣ):K)
    (finrank_pos (R := K) (M := X.V))
  have hn : z ≠ 0 := by
    intro he
    rw [he,zero_pow (finrank_pos (R := K) (M := X.V)).ne'] at hz
    exact (d⁻¹).ne_zero hz.symm
  let t : Kˣ := Units.mk0 z hn
  let m : X.V ≃ₗ[K] X.V := LinearEquiv.smulOfUnit t
  let f := (X.act g).trans m
  have he (v : X.V) : f v = z • X.act g v := rfl
  refine ⟨f,?_,?_⟩
  · intro x v
    rw [he,he,e.intertwine,map_smul]
  · have hh : f.toLinearMap = z • (X.act g).toLinearMap := LinearMap.ext he
    apply Units.ext
    rw [LinearEquiv.coe_det,hh,LinearMap.det_smul,hz,← LinearEquiv.coe_det]
    exact congrArg Units.val (inv_mul_cancel d)

theorem triality (σ : Equiv.Perm (Fin 3)) (h : σ 0 = 0) (k : σ 1 = 1) : σ = 1 := by
  have h0 : σ 2 ≠ 0 := by rw [← h]; exact σ.injective.ne (by decide)
  have h1 : σ 2 ≠ 1 := by rw [← k]; exact σ.injective.ne (by decide)
  ext1 i
  fin_cases i
  · exact h
  · exact k
  change σ 2 = 2
  omega

/-- External Lie-theoretic inputs. The first alternative covers
trivial diagram groups. The second and third use only the adjoint
image of SL or SO. For an omitted vector determinant Inn is enlarged
to the adjoint image of O. In the last alternative diagram automorphisms
permute the outer nodes, with the two half-spin nodes marked 0,1. -/
inductive Diagram (C : CM G K I) (A : Ideal T) (Inn : Set (A.J ≃ₗ[K] A.J)) : Prop
  | rigid (all : ∀ a, A.Lie a → a ∈ Inn)
  | linear {X : Column.{_,_,u} G K} (e : A.Occurs X)
      (sl : ∀ a, A.Lie a → ∀ f, e.Twist a f → LinearEquiv.det f = 1 → a ∈ Inn)
  | vector {X : Column.{_,_,u} G K} (e : A.Occurs X) (p : Column.Pair C X X)
      (s : Column.Volume C X)
      (so : ∀ a, A.Lie a → ∀ f, e.Twist a f → LinearEquiv.det f = 1 →
        (∀ x y, p.q (f x) (f y) = p.q x y) → a ∈ Inn)
  | omitted {X : Column.{_,_,u} G K} (e : A.Occurs X) (p : Column.Pair C X X)
      (orth : ∀ a, A.Lie a → ∀ f, e.Twist a f →
        (∀ x y, p.q (f x) (f y) = p.q x y) → a ∈ Inn)
  | spin {X Y : Column.{_,_,u} G K} (e : A.Occurs X) (f : A.Occurs Y)
      (σ : (A.J ≃ₗ[K] A.J) → Equiv.Perm (Fin 3))
      (first : ∀ a, A.Lie a → ∀ u, e.Twist a u → σ a 0 = 0)
      (second : ∀ a, A.Lie a → ∀ u, f.Twist a u → σ a 1 = 1)
      (ker : ∀ a, A.Lie a → σ a = 1 → a ∈ Inn)

/-- Lemma normal, assuming the corresponding classical entry in
the list of representations. -/
theorem Diagram.inner [IsAlgClosed K] {Inn : Set (A.J ≃ₗ[K] A.J)}
    (D : Diagram C A Inn) {g : G} (hg : C.trivial g) : A.adjoint g ∈ Inn := by
  have ha : A.Lie (A.adjoint g) := A.normal g
  cases D with
  | rigid h => exact h _ ha
  | linear e sl =>
    obtain ⟨f,hf,hd⟩ := e.special g
    exact sl _ ha f hf hd
  | @vector X e p s so => exact so _ ha (X.act g) (e.intertwine g) (s.det hg) (p.action hg)
  | @omitted X e p orth => exact orth _ ha (X.act g) (e.intertwine g) (p.action hg)
  | @spin X Y e f σ first second ker =>
    exact ker _ ha (triality _ (first _ ha (X.act g) (e.intertwine g))
      (second _ ha (Y.act g) (f.intertwine g)))

end Nilsson.FourMain.Ideal

#print axioms Nilsson.FourMain.Ideal.Occurs.special
#print axioms Nilsson.FourMain.Ideal.triality
#print axioms Nilsson.FourMain.Ideal.Diagram.inner
