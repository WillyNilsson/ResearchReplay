module

public import Nilsson.Density

/-!
# The cross block of the Selmer obstruction

In the two independent coordinate families the matrix A gives the form
D(z,w) = P(z)ᵀ A Q(w). The diagonal identity for b on inserted forms
recovers A because the transposed term sees the opposite families.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Obstruction
open Matrix

variable {I E V J : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup E] [Module F E] [AddCommGroup V] [Module F V]

def coord (P : E →ₗ[F] Long I) (a : Idx I) : E →ₗ[F] F := (LinearMap.proj a).comp P

def rankOne (p q : E →ₗ[F] F) : Form F E :=
  LinearMap.mk₂ F (fun z w => p z * q w)
    (by intros; rw [map_add, add_mul])
    (by intros; rw [map_smul, smul_mul_assoc])
    (by intros; rw [map_add, mul_add])
    (by intros; rw [map_smul, mul_smul_comm])

/-- Insert the nonsymmetric cross block before applying c. -/
def cross (P Q : E →ₗ[F] Long I) : Big I →ₗ[F] Form F E where
  toFun A := LinearMap.mk₂ F (fun z w => P z ⬝ᵥ (A *ᵥ Q w))
    (by intros; rw [map_add, add_dotProduct])
    (by intros; rw [map_smul, smul_dotProduct])
    (by intros; rw [map_add, mulVec_add, dotProduct_add])
    (by intros; rw [map_smul, mulVec_smul, dotProduct_smul])
  map_add' := by
    intro A B
    ext z w
    change P z ⬝ᵥ ((A+B) *ᵥ Q w) = P z ⬝ᵥ (A *ᵥ Q w) + P z ⬝ᵥ (B *ᵥ Q w)
    rw [add_mulVec, dotProduct_add]
  map_smul' := by
    intro r A
    ext z w
    change P z ⬝ᵥ ((r • A) *ᵥ Q w) = r • (P z ⬝ᵥ (A *ᵥ Q w))
    rw [smul_mulVec, dotProduct_smul]

omit [DecidableEq I] in
theorem cross_apply (P Q : E →ₗ[F] Long I) (A : Big I) (z w : E) :
    cross P Q A z w = P z ⬝ᵥ (A *ᵥ Q w) := rfl

theorem cross_single (P Q : E →ₗ[F] Long I) (a d : Idx I) :
    cross P Q (single a d 1) = rankOne (coord P a) (coord Q d) := by
  ext z w
  change P z ⬝ᵥ ((single a d 1) *ᵥ Q w) = P z a * Q w d
  rw [single_mulVec_eq, dotProduct_smul, dotProduct_single, mul_one, one_mul,
    smul_eq_mul, mul_comm]

def crossTensor (X Y : Idx I → E) (f : Big I →ₗ[F] V)
    (b : V →ₗ[F] V →ₗ[F] Form F E) : Big I →ₗ[F] Big I →ₗ[F] Big I :=
  LinearMap.mk₂ F (fun A B => Matrix.of fun i j => b (f A) (f B) (X i) (Y j))
    (by intros; ext; simp only [map_add, LinearMap.add_apply, of_apply, Matrix.add_apply])
    (by intros; ext; simp only [map_smul, LinearMap.smul_apply, of_apply, Matrix.smul_apply])
    (by intros; ext; simp only [map_add, LinearMap.add_apply, of_apply, Matrix.add_apply])
    (by intros; ext; simp only [map_smul, LinearMap.smul_apply, of_apply, Matrix.smul_apply])

def crossEval (b : V →ₗ[F] V →ₗ[F] Form F E) (z w : E) : Form F V :=
  LinearMap.mk₂ F (fun A B => b A B z w)
    (by intros; simp only [map_add, LinearMap.add_apply])
    (by intros; simp only [map_smul, LinearMap.smul_apply])
    (by intros; simp only [map_add, LinearMap.add_apply])
    (by intros; simp only [map_smul, LinearMap.smul_apply])

omit [DecidableEq I] in
theorem cross_sum (X Y : Idx I → E) (f : Big I →ₗ[F] V)
    (b : V →ₗ[F] V →ₗ[F] Form F E) (A B : Big I) (v w : Long I) :
    b (f A) (f B) (∑ i, v i • X i) (∑ j, w j • Y j) =
      v ⬝ᵥ (crossTensor X Y f b A B *ᵥ w) := by
  change _ = ∑ i, v i * ∑ j, b (f A) (f B) (X i) (Y j) * w j
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  simp_rw [mul_comm (w _) _]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem cross_proj (P : E →ₗ[F] Long I) (X : Idx I → E)
    (h : ∀ i, P (X i) = Pi.single i 1) (v : Long I) :
    P (∑ i, v i • X i) = v := by
  funext j
  simp [map_sum, h, Finset.sum_apply, Pi.single_apply]

omit [DecidableEq I] in
theorem cross_null (P : E →ₗ[F] Long I) (X : Idx I → E)
    (h : ∀ i, P (X i) = 0) (v : Long I) :
    P (∑ i, v i • X i) = 0 := by
  simp [map_sum, h]

/-- The diagonal law, basis colors and admissibility all hold for a single
choice of tensor. No rank or symmetry of the row and column terms is needed. -/
theorem cross_grid (x y : E) (X Y : Idx I → E) (P Q : E →ₗ[F] Long I) (u : J → E)
    (hPX : ∀ i, P (X i) = Pi.single i 1) (hQY : ∀ i, Q (Y i) = Pi.single i 1)
    (hPY : ∀ i, P (Y i) = 0) (hQX : ∀ i, Q (X i) = 0)
    (hPx : P x = 0) (hPy : P y = 0) (hQx : Q x = 0) (hQy : Q y = 0)
    (hPu : ∀ i, P (u i) = 0) (hQu : ∀ i, Q (u i) = 0)
    (c : Form F E →ₗ[F] V) (b : V →ₗ[F] V →ₗ[F] Form F E)
    (hs : ∀ A B, b A B = b B A)
    (hd : ∀ D z w, b (c D) (c D) z w = D z w + D w z)
    (S : E → E → Form F V) (row col : E → Form F V)
    (hS : ∀ z w A B, S z w A B = b A B z w + row z A B + col w A B)
    (K : E → E → Submodule F V)
    (hK : ∀ z w D, (∀ t, D z t = 0) → (∀ t, D w t = 0) →
      (∀ t, D t z = 0) → (∀ t, D t w = 0) →
      (∀ i t, D (u i) t = 0) → (∀ i t, D t (u i) = 0) → c D ∈ K z w) :
    ∃ T : Big I →ₗ[F] Big I →ₗ[F] Big I,
      (∀ A B, T A B = T B A) ∧ (∀ A, T A A = A) ∧
      (∀ a b' d e i j : Idx I, T (single a b' 1) (single d e 1) i j =
        b (c (rankOne (coord P a) (coord Q b'))) (c (rankOne (coord P d) (coord Q e))) (X i) (Y j)) ∧
      Nonempty (Grid T
        (fun v w => S (x + ∑ i, v i • X i) (y + ∑ i, w i • Y i))
        (fun v w => K (x + ∑ i, v i • X i) (y + ∑ i, w i • Y i))) := by
  let f := c.comp (cross P Q)
  refine ⟨crossTensor X Y f b, ?_, ?_, ?_, ?_⟩
  · intro A B
    ext i j
    change b (f A) (f B) (X i) (Y j) = b (f B) (f A) (X i) (Y j)
    rw [hs]
  · intro A
    ext i j
    change b (c (cross P Q A)) (c (cross P Q A)) (X i) (Y j) = A i j
    rw [hd, cross_apply, cross_apply, hPX, hQY, hPY, zero_dotProduct, add_zero,
      mulVec_single_one, single_dotProduct, one_mul]
    rfl
  · intro a b' d e i j
    change b (c (cross P Q (single a b' 1))) (c (cross P Q (single d e 1))) (X i) (Y j) = _
    rw [cross_single, cross_single]
  let r := fun v : Long I =>
    (row (x + ∑ i, v i • X i) + crossEval b (x + ∑ i, v i • X i) y).compl₁₂ f f
  let s := fun w : Long I =>
    (col (y + ∑ i, w i • Y i) + crossEval b x (∑ i, w i • Y i)).compl₁₂ f f
  refine ⟨⟨f, ?_, r, s, ?_⟩⟩
  · intro v w A hA
    obtain ⟨hl,hr⟩ := hA
    apply hK _ _ (cross P Q A)
    · intro t
      rw [cross_apply, map_add, hPx, zero_add, cross_proj P X hPX, dotProduct_mulVec, hl,
        zero_dotProduct]
    · intro t
      rw [cross_apply, map_add, hPy, zero_add, cross_null P Y hPY, zero_dotProduct]
    · intro t
      rw [cross_apply, map_add, hQx, zero_add, cross_null Q X hQX, mulVec_zero, dotProduct_zero]
    · intro t
      rw [cross_apply, map_add, hQy, zero_add, cross_proj Q Y hQY, hr, dotProduct_zero]
    · intro i t
      rw [cross_apply, hPu, zero_dotProduct]
    · intro i t
      rw [cross_apply, hQu, mulVec_zero, dotProduct_zero]
  · intro v w A B
    let Vx := ∑ i, v i • X i
    let Wy := ∑ i, w i • Y i
    change S (x+Vx) (y+Wy) (f A) (f B) =
      v ⬝ᵥ (crossTensor X Y f b A B *ᵥ w) +
        (row (x+Vx) (f A) (f B) + b (f A) (f B) (x+Vx) y) +
        (col (y+Wy) (f A) (f B) + b (f A) (f B) x Wy)
    rw [hS, ← cross_sum]
    simp only [Vx, Wy, map_add, LinearMap.add_apply]
    have hexp (a b c d e f : F) : a+b+(c+d)+e+f = d+(e+(a+b))+(f+c) := by ac_rfl
    exact hexp _ _ _ _ _ _

end Nilsson.Obstruction

#print axioms Nilsson.Obstruction.cross_grid
