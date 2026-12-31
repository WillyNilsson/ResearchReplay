module

public import Nilsson.RealAverage

/-!
# The finite tuple in Proposition realize

Only the certificate form of the real Nullstellensatz is needed as
an external result. The algebra of all polynomials and the invariant
algebra are kept separate.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Compact

open Finset RealBounds

variable {ι A P K X R : Type*} [CommRing A] [Algebra ℚ A] [CommRing P] [Algebra ℝ P]
    [Field K] [CharZero K] {G : Tests.System K} [CommRing R] [Algebra ℝ R]

/-- Real Nullstellensatz for the chosen polynomial model. -/
def Certificates (ev : X → R →ₐ[ℝ] ℝ) : Prop :=
  ∀ Z : Set R, (¬ ∃ x : X, ∀ z ∈ Z, ev x z = 0) →
    ∃ (m n : ℕ) (f : Fin m → R) (h : Fin n → R) (q : Fin n → Z),
      (-1:R) = (∑ i, f i ^ 2) + ∑ j, h j * (q j).val

namespace Reynolds

variable (D : Reynolds P R) (ev : X → R →ₐ[ℝ] ℝ)

def characterAt (x : X) : P →ₐ[ℝ] ℝ := (ev x).comp D.incl

theorem solve (ns : Certificates ev) (φ : P →ₐ[ℝ] ℝ)
    (pos : ∀ f, 0 ≤ φ (D.av (f^2))) :
    ∃ x, D.characterAt ev x = φ := by
  let Z := Set.range (fun q : P => D.incl q - algebraMap ℝ R (φ q))
  by_contra hn
  have he : ¬ ∃ x : X, ∀ z ∈ Z, ev x z = 0 := by
    rintro ⟨x,hx⟩
    apply hn
    refine ⟨x,?_⟩
    ext q
    have hh := hx _ (Set.mem_range_self q)
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_eq_zero] at hh
    exact hh
  obtain ⟨m,n,f,h,q,hcert⟩ := ns Z he
  have kill (s : R) (v : Z) : φ (D.av (s*v.val)) = 0 := by
    obtain ⟨t,ht⟩ := v.property
    rw [← ht, mul_sub, map_sub, D.invariant, mul_comm s, ← Algebra.smul_def,
      map_smul, map_sub, map_mul, map_smul, smul_eq_mul, mul_comm, sub_self]
  have hc := congrArg (fun r => φ (D.av r)) hcert
  simp only [map_neg, D.one, map_one, map_add, map_sum, kill, sum_const_zero, add_zero] at hc
  exact (show (-1:ℝ) < 0 by norm_num).not_ge (hc.symm ▸ sum_nonneg (fun i _ => pos (f i)))

theorem finite (origin : A →+* testAlgebra G) (C : Presentation A P ι)
    (roots : ∀ r : K, ∃ t, t*t = r) (χ : testAlgebra G →+* ℝ)
    (h : D.Decomposes origin C) (ns : Certificates ev) :
    ∃ x : X, ∀ a, ev x (D.incl (C.model a)) = χ (origin a) := by
  obtain ⟨φ,hφ,hp⟩ := D.averaged origin C roots χ h
  obtain ⟨x,hx⟩ := D.solve ev ns φ hp
  refine ⟨x,fun a => ?_⟩
  change D.characterAt ev x _ = _
  rw [hx,hφ]

/-- Only polynomial separation of distinct compact orbits is needed
from Stone-Weierstrass. The averages preserve the two inequalities. -/
theorem orbit (C : Presentation A P ι) (O : X → Set X)
    (separate : ∀ x y, y ∉ O x → ∃ f : R,
      (∀ z ∈ O x, ev z f ≤ 0) ∧ (∀ z ∈ O y, 1 ≤ ev z f))
    (bounds : ∀ x f a, ((∀ z ∈ O x, ev z f ≤ a) → D.characterAt ev x (D.av f) ≤ a) ∧
      ((∀ z ∈ O x, a ≤ ev z f) → a ≤ D.characterAt ev x (D.av f)))
    (x y : X) (h : ∀ a, ev x (D.incl (C.model a)) = ev y (D.incl (C.model a))) :
    y ∈ O x := by
  have he := C.on_span (D.characterAt ev x).toLinearMap (D.characterAt ev y).toLinearMap h
  by_contra hn
  obtain ⟨f,hx,hy⟩ := separate x y hn
  have hh : D.characterAt ev x (D.av f) = D.characterAt ev y (D.av f) :=
    LinearMap.congr_fun he _
  exact one_pos.not_ge ((bounds y f 1).2 hy |>.trans (hh ▸ (bounds x f 0).1 hx))

end Reynolds
end Nilsson.Compact

#print axioms Nilsson.Compact.Reynolds.solve
#print axioms Nilsson.Compact.Reynolds.finite
#print axioms Nilsson.Compact.Reynolds.orbit
