module

public import Nilsson.AffineCriterion

/-!
Chains of points with integral tangent coefficients. The same
construction will be used for directed paths.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine.Edge

abbrev Chain (X I : Type*) := X × I →₀ ℤ

variable {X I B : Type*} [DecidableEq I] [Fintype I] [AddCommGroup B] {s : ℕ}

def label (x : X) : (I → ℤ) →ₗ[ℤ] Chain X I where
  toFun d := ∑ i, d i • Finsupp.single (x,i) 1
  map_add' d e := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' z d := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,RingHom.id_apply]

theorem label_basis (x : X) (i : I) :
    label x (Pi.single i 1) = Finsupp.single (x,i) 1 := by
  change (∑ j, (Pi.single i 1 : I → ℤ) j • _) = _
  simp [Pi.single_apply,ite_smul]

def extendLabels (f : X → (I → ℤ) →ₗ[ℤ] B) : Chain X I →ₗ[ℤ] B :=
  Finsupp.linearCombination ℤ (fun p => f p.1 (Pi.single p.2 1))

theorem extend_label (f : X → (I → ℤ) →ₗ[ℤ] B) (x : X) (d : I → ℤ) :
    extendLabels f (label x d) = f x d := by
  change extendLabels f (∑ i, d i • Finsupp.single (x,i) 1) = _
  simp only [extendLabels,map_sum,map_zsmul,Finsupp.linearCombination_single,one_smul]
  rw [show (∑ i, d i • f x (Pi.single i 1)) = f x (∑ i, d i • Pi.single i 1) by
    rw [map_sum]; simp only [map_zsmul]]
  congr 1
  funext j
  simp [Finset.sum_apply,Pi.single_apply]

theorem label_induction {P : Chain X I → Prop} (x : Chain X I)
    (hz : P 0) (ha : ∀ a b, P a → P b → P (a+b))
    (hl : ∀ (y : X) (d : I → ℤ), P (label y d)) : P x := by
  induction x using Finsupp.induction_linear with
  | zero => exact hz
  | add x y hx hy => exact ha x y hx hy
  | single p z =>
    rcases p with ⟨y,i⟩
    have h := hl y (z • Pi.single i 1)
    rw [map_zsmul,label_basis,Finsupp.smul_single,smul_eq_mul,mul_one] at h
    exact h

omit [DecidableEq I] in
theorem label_point (P : Point I s) (d : I → ℤ) :
    label P d = tangentVertex P d := rfl

theorem mass_label (P : Point I s) (d : I → ℤ) :
    mass I s (label P d) = d := mass_tangent _ _

def AffineMap.tangent (A : AffineMap I s) : (I → ℤ) →ₗ[ℤ] (I → ℤ) :=
  LinearMap.pi fun i => ∑ j, A.matrix i j • LinearMap.proj j

omit [DecidableEq I] in
theorem AffineMap.tangent_apply (A : AffineMap I s) (d : I → ℤ) (i : I) :
    A.tangent d i = ∑ j, A.matrix i j * d j := by
  simp [tangent,LinearMap.pi_apply,LinearMap.sum_apply]

theorem AffineMap.transport_label (A : AffineMap I s) (P : Point I s) (d : I → ℤ) :
    A.transport (label P d) = label (A.point P) (A.tangent d) := by
  have he : A.transport = extendLabels (fun Q => (label (A.point Q)).comp A.tangent) := by
    unfold transport extendLabels
    congr 1
    funext p
    rw [LinearMap.comp_apply,label_point]
    congr 1
    funext i
    simp [AffineMap.tangent_apply,Pi.single_apply,mul_ite]
  rw [he,extend_label,LinearMap.comp_apply]

end Nilsson.Affine.Edge
