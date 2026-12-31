module

public import Nilsson.BitBridge
public import Nilsson.ShaEigenCt

/-! Global pairing law together with eq:evaleigen and eq:bitdensity at each chosen site. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase
open IntermediateField Module IsLocalRing
open scoped Classical

variable {E k L P C : Type*} [AddCommGroup E] [Module F E] [Fintype E]
  [Field k] [Field L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L]
  {M : Plane E} [Fintype P] [AddCommGroup C]

theorem density_ctbits (A : Action Gal(L/k) M) (x y : Gal(L/k) → E)
    (γ : Gal(L/k) → F) (hx : A.Cocycle x) (hy : A.Cocycle y) (hγ : A.Gamma x y γ)
    (fixed : ∀ z, (∀ g, A.ρ g z = z) → z = 0)
    (hi : LinearIndependent F ![A.cls x hx,A.cls y hy]) (hn : (-1 : L) ≠ 1)
    (a : E) (ι : F →+ C) (faithful : Function.Injective ι)
    (values : (P → F) → F)
    (K Ω : P → Type*) [∀ p, Field (K p)] [∀ p, Field (Ω p)]
    [∀ p, Algebra k (K p)] [∀ p, Algebra k (Ω p)]
    (R : P → Type*) [∀ p, CommRing (R p)] [∀ p, HenselianLocalRing (R p)]
    [∀ p, IsIntegrallyClosed (R p)] [∀ p, Algebra (R p) (K p)] [∀ p, IsFractionRing (R p) (K p)]
    [∀ p, Finite (ResidueField (R p))]
    (odd : ∀ p, (2 : ResidueField (R p)) ≠ 0)
    (i : ∀ p, L →ₐ[k] Ω p) (j : ∀ p, K p →ₐ[k] Ω p)
    (selected : P → Local P ι)
    (S : ∀ p, (selected p).Site A x y γ p (i p).toRingHom (j p).toRingHom)
    {T : Type} [Fintype T] (extra : T → Local P ι)
    (ordinary : ∀ t, (extra t).Ordinary)
    (original : ι (values 0) = (∑ p, (selected p).inv (selected p).original) +
      ∑ t, (extra t).inv (extra t).original)
    (twisted : ∀ v, ι (values v) = (∑ p, (selected p).inv ((selected p).twisted v)) +
      ∑ t, (extra t).inv ((extra t).twisted v)) :
    let B := fixedField (A.stab x hx a)
    finrank k B = 4 ∧
      ∃ (α : B) (f : ∀ p, B →ₐ[k] K p),
        α ≠ 0 ∧ IsSquare (Algebra.norm k α) ∧
        (∀ c : k, ∀ z : B, α ≠ algebraMap k B c * z ^ 2) ∧
        (∀ p, ∀ f' : B →ₐ[k] K p, f' = f p) ∧
        (∀ v, values v = values 0 + ∑ p, v p * squareBit (f p α)) ∧
        ∀ (p : P) (pb : PowerBasis k B) (D : Pencil.Model pb α (R p) (K p)),
          (D.T.map (residue (R p))).charpoly.Separable → D.LocalResult (squareBit (f p α)) := by
  obtain ⟨four,α,f,ne,sq,nonscalar,uniq,values_eq⟩ :=
    quartic_ctbits A x y γ hx hy hγ fixed hi hn a ι faithful values K Ω i j selected S
      extra ordinary original twisted
  have := Algebra.isSeparable_tower_bot_of_isSeparable k (fixedField (A.stab x hx a)) L
  exact ⟨four,α,f,ne,sq,nonscalar,uniq,values_eq,
    fun p pb D sep => D.local_result (odd p) four sq sep (f p) (uniq p)⟩

end Nilsson.ShaBase
end
