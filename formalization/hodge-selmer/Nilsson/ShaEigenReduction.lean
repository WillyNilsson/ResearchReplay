module

public import Nilsson.ShaEigenSimple
public import Nilsson.ShaEigenHensel

/-! Lift an entire eigenvector over a simple residue root, then
transfer the derivative-weighted quadratic value through reduction. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase.Pencil
open Matrix Polynomial IsLocalRing
open scoped Classical

variable {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι]

theorem map_derivative (φ : R →+* S) (T : Matrix ι ι R) (a : R) :
    (T.map φ).charpoly.derivative.eval (φ a) = φ (T.charpoly.derivative.eval a) := by
  rw [charpoly_map,derivative_map,eval_map,eval₂_at_apply]

omit [DecidableEq ι] in
theorem map_action (φ : R →+* S) (T : Matrix ι ι R) (v : ι → R) :
    T.map φ *ᵥ (φ ∘ v) = φ ∘ (T *ᵥ v) := by
  exact funext fun i => (φ.map_mulVec T v i).symm

omit [DecidableEq ι] in
theorem map_quad (φ : R →+* S) (G : Matrix ι ι R) (v : ι → R) :
    φ (v ⬝ᵥ (G *ᵥ v)) = (φ ∘ v) ⬝ᵥ (G.map φ *ᵥ (φ ∘ v)) := by
  rw [φ.map_dotProduct,map_action]

variable [HenselianLocalRing R] (T G : Matrix ι ι R) (t : ResidueField R)
  (ht : (T.map (residue R)).charpoly.IsRoot t)
  (hs : (T.map (residue R)).charpoly.derivative.eval t ≠ 0)
  (z : ι → ResidueField R) (hz : z ≠ 0) (eig : T.map (residue R) *ᵥ z = t • z)

include ht hs eig in
theorem lift_vector :
    ∃ (a : R) (w : ι → R), residue R a = t ∧ residue R ∘ w = z ∧
      T.charpoly.IsRoot a ∧ T *ᵥ w = a • w := by
  rw [charpoly_map] at ht hs
  obtain ⟨a,ha,hat⟩ := root_lift T.charpoly T.charpoly_monic t ht hs
  subst t
  obtain ⟨q,hq,hT⟩ := projection T a ha
  let d := residue R (T.charpoly.derivative.eval a)
  have dn : d ≠ 0 := by
    rw [derivative_map,eval_map,eval₂_at_apply] at hs
    exact hs
  choose v hv using (fun i => residue_surjective (R := R) ((d⁻¹ • z) i))
  refine ⟨a,aeval T q *ᵥ v,rfl,?_,ha,hT v⟩
  rw [← map_action,poly_map,show residue R ∘ v = d⁻¹ • z from funext hv,
    mulVec_smul,poly_act _ _ z eig,eval_map,eval₂_at_apply,hq,inv_smul_smul₀ dn]

include ht hs hz eig in
theorem value_ne (adj : Tᵀ * G = G * T) (inv : IsUnit G.det) :
    (T.map (residue R)).charpoly.derivative.eval t *
      (z ⬝ᵥ (G.map (residue R) *ᵥ z)) ≠ 0 := by
  apply mul_ne_zero hs
  apply nonisotropic _ _ hs _ hz eig ht
  · have h := congrArg (fun M => Matrix.map M (residue R)) adj
    simp only [Matrix.map_mul] at h
    exact h
  have h := (residue_ne_zero_iff_isUnit _).mpr inv
  rw [RingHom.map_det,RingHom.mapMatrix_apply] at h
  exact h

variable (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] [IsIntegrallyClosed R]

include ht hs hz eig in
theorem transfer_value (odd : (2 : ResidueField R) ≠ 0) (adj : Tᵀ * G = G * T) (inv : IsUnit G.det) :
    ∃ (a : R) (w : ι → R), residue R a = t ∧ residue R ∘ w = z ∧
      T.charpoly.IsRoot a ∧ T *ᵥ w = a • w ∧
      (IsSquare (algebraMap R K (T.charpoly.derivative.eval a * (w ⬝ᵥ (G *ᵥ w)))) ↔
        IsSquare ((T.map (residue R)).charpoly.derivative.eval t *
          (z ⬝ᵥ (G.map (residue R) *ᵥ z)))) := by
  obtain ⟨a,w,hat,hw,ha,he⟩ := lift_vector T t ht hs z eig
  refine ⟨a,w,hat,hw,ha,he,?_⟩
  have hh : residue R (T.charpoly.derivative.eval a * (w ⬝ᵥ (G *ᵥ w))) =
      (T.map (residue R)).charpoly.derivative.eval t * (z ⬝ᵥ (G.map (residue R) *ᵥ z)) := by
    rw [map_mul,map_quad,← map_derivative,hat,hw]
  rw [← hh]
  exact square_residue K odd _ (by rw [hh]; exact value_ne T G t ht hs z hz eig adj inv)

end Nilsson.ShaBase.Pencil
end
