module

public import Nilsson.FourSharpNormal
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Tactic.NormNum

/-! # The large normal closure test in Corollary gallist -/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp.Lattice

open Finset Module
open scoped Classical

variable {I J G K W D : Type*} [Fintype I] [Group G] [Field K] [AddCommGroup W]
    [Module K W] [Fintype D]

/-- Images of an odd regular orbit. The coordinate formula uses a
choice of one embedding per pair. Its doubled version is invariant
under change of this choice. -/
def image (v : Emb I → W) : X I →+ W where
  toFun m := ∑ i, m i • v (i,false)
  map_zero' := by simp
  map_add' m n := by simp [add_smul,sum_add_distrib]

theorem image_basis (v : Emb I → W) (i : I) :
    image v (basis i) = v (i,false) := by
  change (∑ j, basis i j • v (j,false)) = _
  simp [basis,ite_smul]

theorem twice (v : Emb I → W) (odd : ∀ i, v (i,true) = -v (i,false))
    (m : X I) : ∑ σ, signed m σ • v σ = (2:ℕ) • image v m := by
  rw [Fintype.sum_prod_type]
  change _ = (2:ℕ) • ∑ i, m i • v (i,false)
  rw [smul_sum]
  apply sum_congr rfl
  intro i _
  simp [signed,odd,two_smul]

namespace Data

variable (A : Data I J)

theorem nonzero (v : Emb I → W) (hv : ∃ i, v (i,false) ≠ 0) (hy : A.Y = ⊤) :
    ∃ j m, A.Allowed j m ∧ image v m ≠ 0 := by
  by_contra! h
  have he : A.Y ≤ (image v).ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro m ⟨j,hj⟩
    exact h j m hj
  obtain ⟨i,hi⟩ := hv
  apply hi
  rw [← image_basis v i]
  exact he (show basis i ∈ A.Y by rw [hy]; trivial)

theorem large (v : Emb I → W) {j : J} {m : X I}
    (hm : A.Allowed j m) (hne : image v m ≠ 0) : A.d ≤ A.rank j := by
  have hx : ∃ i, m i ≠ 0 := by
    by_contra! h
    exact hne (by rw [show m = 0 from funext h,map_zero])
  obtain ⟨i,hi⟩ := hx
  have hs : (m i).natAbs ≤ norm m := single_le_sum
    (f:=fun i => (m i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have ht : 1 ≤ norm m := by omega
  exact le_trans (by simpa using Nat.mul_le_mul_left A.d ht) hm.2

theorem sufficient (j : J) (h : A.d ≤ A.rank j)
    (fixes : ∀ σ τ, A.same j σ τ → σ = τ) : A.Y = ⊤ := by
  apply generate
  intro i
  apply A.mem (j:=j)
  refine ⟨fun σ τ e => by rw [fixes σ τ e],?_⟩
  have hn : norm (basis i) = 1 := by
    unfold norm
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · simp [basis]
    intro k _ hk
    simp [basis,hk.symm]
  rwa [hn,mul_one]

/-- H(j) is the image in G of the subgroup fixing the normal
closure of the j-th field. Its orbits refine the stabilizer orbits
appearing in the definition of the lattice. -/
theorem gallist [CharZero K] (hy : A.Y = ⊤) {ρ : G →* (W ≃ₗ[K] W)}
    {u : Basis D K W} (M : Monomial ρ u) (v : Emb I → W)
    (hv : ∃ i, v (i,false) ≠ 0) (odd : ∀ i, v (i,true) = -v (i,false))
    (τ : G → Equiv.Perm (Emb I)) (orbit : ∀ g σ, ρ g (v σ) = v (τ g σ))
    (H : J → Subgroup G) (normal : ∀ j, (H j).Normal)
    (refines : ∀ j g, g ∈ H j → ∀ σ, A.same j σ (τ g σ)) :
    ∃ j, A.d ≤ A.rank j ∧ H j = ⊥ := by
  obtain ⟨j,m,hm,hn⟩ := A.nonzero v hv hy
  refine ⟨j,A.large v hm hn,M.detect (normal j) (x:=(2:ℕ) • image v m) ?_ ?_⟩
  · intro g hg
    rw [← twice v odd m,map_sum]
    refine Eq.trans ?_ (Equiv.sum_comp (τ g) (fun σ => signed m σ • v σ))
    apply sum_congr rfl
    intro σ _
    rw [map_zsmul,orbit,hm.1 _ _ (refines _ _ hg σ)]
  rw [← Nat.cast_smul_eq_nsmul K]
  intro h
  apply hn
  have he := congrArg (fun x : W => ((2:ℕ):K)⁻¹ • x) h
  simpa only [inv_smul_smul₀ (by norm_num : ((2:ℕ):K) ≠ 0),smul_zero] using he

end Data
end Nilsson.FourSharp.Lattice

#print axioms Nilsson.FourSharp.Lattice.twice
#print axioms Nilsson.FourSharp.Lattice.Data.sufficient
#print axioms Nilsson.FourSharp.Lattice.Data.gallist
