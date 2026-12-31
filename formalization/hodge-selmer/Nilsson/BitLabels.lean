module

public import Nilsson.BitCubic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-! A label has characteristic polynomial (X−t) times a cubic.
Exactly three labels give that polynomial. -/

@[expose] public section
noncomputable section
namespace Nilsson.Bit
open Module Polynomial
open scoped Classical

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

def shift (s : Labels k E) (σ : Gal(E/k)) : Labels k E :=
  (s.1,⟨σ s.2.val,by
    rintro ⟨x,hx⟩
    exact s.2.property ⟨x,σ.injective ((σ.commutes x).trans hx)⟩⟩)

theorem shift_delta (s : Labels k E) (σ : Gal(E/k)) : delta (shift s σ) = delta s := by
  unfold delta shift
  simp only [minpoly.algEquiv_eq]

theorem scalar_charpoly (t : k) :
    (Algebra.lmul k k t).charpoly = X - C t := by
  have he : Algebra.lmul k k t = (0 : Module.End k k) - (-t) • 1 := by
    apply LinearMap.ext
    intro x
    change t*x = 0 - (-t)*x
    simp
  rw [he,LinearMap.charpoly_sub_smul,LinearMap.charpoly_zero,finrank_self,pow_one,
    X_comp,map_neg,sub_eq_add_neg]

variable [Finite E] (d : finrank k E = 3) (s : Labels k E)
include d

theorem cubic_charpoly : (Algebra.lmul k E s.2.val).charpoly = minpoly k s.2.val := by
  obtain ⟨p,hp⟩ := basis_exists d s
  rw [← hp,← LinearMap.charpoly_toMatrix _ p.basis,← Algebra.leftMulMatrix_apply,
    charpoly_leftMulMatrix]

theorem shift_injective : Function.Injective (shift s) := by
  obtain ⟨p,hp⟩ := basis_exists d s
  intro σ τ he
  have hh : σ s.2.val = τ s.2.val := congrArg (fun t : Labels k E => t.2.val) he
  rw [← hp] at hh
  have h := p.algHom_ext (f := σ.toAlgHom) (g := τ.toAlgHom) hh
  exact AlgEquiv.ext fun x => DFunLike.congr_fun h x

theorem shift_exhaust (r : Labels k E) (he : poly s = poly r) :
    ∃ σ, shift s σ = r := by
  have ht := (root_iff d r s.1).mp (he ▸ (root_iff d s _).mpr rfl)
  have hc : minpoly k s.2.val = minpoly k r.2.val := by
    unfold poly at he
    rw [ht] at he
    exact mul_left_cancel₀ (X_sub_C_ne_zero _) he
  obtain ⟨p,hp⟩ := basis_exists d s
  have hz : aeval r.2.val (minpoly k p.gen) = 0 := by rw [hp,hc,minpoly.aeval]
  let f := p.lift _ hz
  let σ : Gal(E/k) := AlgEquiv.ofBijective f ⟨f.injective,Finite.surjective_of_injective f.injective⟩
  refine ⟨σ,Prod.ext ht (Subtype.ext ?_)⟩
  change f s.2.val = r.2.val
  rw [← hp]
  exact p.lift_gen _ hz

theorem labels_count :
    Nat.card (Labels k E) = Nat.card k * (Nat.card k ^ 3 - Nat.card k) := by
  have := Finite.of_injective _ (algebraMap k E).injective
  let U := Set.range (algebraMap k E)
  have hc : Nat.card U = Nat.card k :=
    Nat.card_congr (Equiv.ofInjective _ (algebraMap k E).injective).symm
  have ht := Nat.card_congr (Equiv.sumCompl (fun x : E => x ∈ U))
  rw [Nat.card_sum,show Nat.card {x : E // x ∈ U} = Nat.card k from hc,
    show Nat.card E = Nat.card k ^ finrank k E from Module.natCard_eq_pow_finrank (K := k),d] at ht
  rw [Nat.card_prod]
  apply congrArg (Nat.card k * ·)
  change Nat.card {x : E // x ∉ U} = _
  omega

end Nilsson.Bit
end
