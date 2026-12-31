module

public import Nilsson.BitRange
public import Nilsson.BitCount

/-! Recognition from the characteristic polynomial and a nonzero
eigenvector on its linear factor. -/

@[expose] public section
noncomputable section
namespace Nilsson.Bit
open Module Polynomial
open scoped Classical

variable {k E : Type*} [Field k] [Field E] [Algebra k E]
  [Finite E] (d : finrank k E = 3) (s : Labels k E)

include d

theorem decompose (T : Operator k) (ht : T.charpoly = poly s)
    (z : Split.V k) (hz : z ≠ 0) (eig : T z = s.1 • z) :
    ∃ P : Chart k E, realizes s P T ∧ P (1,0) = z := by
  obtain ⟨ψ,hψ,hT⟩ := cubic_action d s T ht
  let L : (k × E) →ₗ[k] Split.V k := {
    toFun x := x.1 • z + ψ x.2
    map_add' x y := by
      rw [Prod.fst_add,Prod.snd_add,add_smul,map_add,add_add_add_comm]
    map_smul' t x := by
      rw [Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,smul_eq_mul,mul_smul,
        map_smul,smul_add] }
  have he (x : k × E) : T (L x) = L (theta s * x) := by
    change T (x.1 • z + ψ x.2) =
      (s.1*x.1) • z + ψ (s.2.val*x.2)
    rw [map_add,map_smul,eig,smul_smul,mul_comm x.1,hT]
  have hi : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    rintro ⟨a,b⟩ hx
    have hh := LinearMap.mem_ker.mp hx
    have hu : L ((theta s * (a,b)) - s.1 • (a,b)) = 0 := by
      rw [map_sub,← he,map_smul,hh,map_zero,smul_zero,sub_zero]
    have hb : (s.2.val - algebraMap k E s.1)*b = 0 := by
      let c := (s.2.val - algebraMap k E s.1)*b
      have ha : theta s * (a,b) - s.1 • (a,b) = (0,c) := by
        exact Prod.ext (sub_self _) (by simp [theta,c,sub_mul,Algebra.smul_def])
      rw [ha] at hu
      change (0:k) • z + ψ c = 0 at hu
      rw [zero_smul,zero_add] at hu
      exact hψ (hu.trans ψ.map_zero.symm)
    have hn : s.2.val - algebraMap k E s.1 ≠ 0 :=
      sub_ne_zero.mpr (fun h => s.2.property ⟨_,h.symm⟩)
    have h0 := (mul_eq_zero.mp hb).resolve_left hn
    subst b
    change a • z + ψ 0 = 0 at hh
    rw [map_zero,add_zero] at hh
    exact (Submodule.mem_bot k).mpr (Prod.ext ((smul_eq_zero.mp hh).resolve_right hz) rfl)
  have hd : finrank k (k × E) = finrank k (Split.V k) := by
    simp [Split.V,finrank_prod,d]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
  refine ⟨LinearEquiv.ofBijective L ⟨hi,hs⟩,he,?_⟩
  change (1:k) • z + ψ 0 = _
  rw [map_zero,add_zero,one_smul]

end Nilsson.Bit
end
