module

public import Nilsson.FourMainHermitian
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! # Orthogonal diagonalization for the CM companion -/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain.Polarized

open Module Finset Submodule
open scoped Classical

variable {k F V : Type*} [Field k] [Field F] [Algebra k F]
    [AddCommGroup V] [Module k V] [Module F V] [IsScalarTower k F V]
    [FiniteDimensional k F] [Algebra.IsSeparable k F] (P : Polarized k F V)

def functional (y : V) : V →ₗ[F] F where
  toFun x := P.herm x y
  map_add' x z := P.add x z y
  map_smul' a x := P.smul a x y

def Regular (W : Submodule F V) := ∀ x ∈ W, (∀ y ∈ W, P.herm x y = 0) → x = 0

theorem symmetry_zero {x y : V} (h : P.herm x y = 0) : P.herm y x = 0 := by
  rw [P.symmetry x y,h,map_zero]

theorem anisotropic [CharZero F] {W : Submodule F V} (h : P.Regular W) (hn : W ≠ ⊥) :
    ∃ x ∈ W, P.herm x x ≠ 0 := by
  by_contra! h0
  apply hn
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  apply h _ hx
  intro y hy
  by_contra he
  let z := (P.herm x y)⁻¹ • x
  have hz : z ∈ W := W.smul_mem _ hx
  have ha : P.herm z y = 1 := by unfold z; rw [P.smul,inv_mul_cancel₀ he]
  have hb : P.herm y z = 1 := by rw [P.symmetry z y,ha,map_one]
  have hc := h0 _ (W.add_mem hz hy)
  rw [P.add,P.add_right,P.add_right,h0 _ hz,h0 _ hy,ha,hb] at hc
  norm_num at hc

theorem remove {W : Submodule F V} (h : P.Regular W) {y : V}
    (hy : y ∈ W) (hn : P.herm y y ≠ 0) :
    let U := W ⊓ LinearMap.ker (P.functional y)
    U < W ∧ P.Regular U ∧ span F ({y} : Set V) ⊔ U = W := by
  let U := W ⊓ LinearMap.ker (P.functional y)
  have project (x : V) (hx : x ∈ W) :
      x - (P.herm x y / P.herm y y) • y ∈ U := by
    refine ⟨W.sub_mem hx (W.smul_mem _ hy),?_⟩
    apply LinearMap.mem_ker.mpr
    rw [map_sub,map_smul]
    change P.herm x y - (P.herm x y / P.herm y y) * P.herm y y = 0
    rw [div_mul_cancel₀ _ hn,sub_self]
  refine ⟨⟨inf_le_left,fun e => hn ((e hy).2)⟩,?_,?_⟩
  · intro z hz h0
    apply h _ hz.1
    intro x hx
    have hh := P.symmetry_zero (h0 _ (project x hx))
    have hzy : P.herm z y = 0 := hz.2
    change P.functional z (x - (P.herm x y / P.herm y y) • y) = 0 at hh
    rw [map_sub,map_smul,show P.functional z y = 0 from P.symmetry_zero hzy,smul_zero,
      sub_zero] at hh
    exact P.symmetry_zero hh
  · apply le_antisymm (sup_le (span_le.mpr (Set.singleton_subset_iff.mpr hy)) inf_le_left)
    intro x hx
    exact Submodule.mem_sup.mpr ⟨_,Submodule.smul_mem _ _
      (subset_span (Set.mem_singleton y)),_,project x hx,add_sub_cancel _ _⟩

variable [CharZero F] [FiniteDimensional F V]

theorem orthogonal (W : Submodule F V) (h : P.Regular W) :
    ∃ s : Finset V, s.card ≤ finrank F W ∧ span F (s : Set V) = W ∧
      (∀ x ∈ s, P.herm x x ≠ 0) ∧ (∀ x ∈ s, ∀ y ∈ s, x ≠ y → P.herm x y = 0) := by
  induction hnW : finrank F W using Nat.strong_induction_on generalizing W with
  | ind n ih =>
    by_cases hw : W = ⊥
    · exact ⟨∅,by simp [hw]⟩
    obtain ⟨y,hy,hn⟩ := P.anisotropic h hw
    let U := W ⊓ LinearMap.ker (P.functional y)
    obtain ⟨hlt,hu,hs⟩ := P.remove h hy hn
    obtain ⟨s,hc,he,hd,hf⟩ := ih (finrank F U) (by rw [← hnW]; exact finrank_lt_finrank_of_lt hlt) U hu rfl
    have eq (z) (hz : z ∈ s) : P.herm z y = 0 :=
      (show z ∈ U from he ▸ subset_span hz).2
    refine ⟨insert y s,?_,?_,?_,?_⟩
    · have hlt' : finrank F U < finrank F W := finrank_lt_finrank_of_lt hlt
      exact (card_insert_le _ _).trans (by omega)
    · rw [coe_insert,span_insert,he]
      exact hs
    · exact fun z hz => (mem_insert.mp hz).elim (fun h => h.symm ▸ hn) (hd z)
    · intro a ha b hb hab
      rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
      · contradiction
      · exact P.symmetry_zero (eq b hb')
      · exact eq a ha'
      · exact hf a ha' b hb' hab

theorem diagonal :
    ∃ (s : Finset V) (e : Basis s F V), (∀ i, P.herm (e i) (e i) ≠ 0) ∧
      (∀ i, P.c (P.herm (e i) (e i)) = P.herm (e i) (e i)) ∧
      ∀ i j, i ≠ j → P.herm (e i) (e j) = 0 := by
  obtain ⟨s,hc,he,hd,hf⟩ := P.orthogonal ⊤ (fun x _ hx => P.nondegenerate x (fun y => hx y trivial))
  have hs : ⊤ ≤ span F (Set.range fun i : s => (i:V)) := by simpa using he.ge
  have hl := linearIndependent_of_top_le_span_of_card_le_finrank hs (by simpa using hc)
  let e := Basis.mk hl hs
  have e0 (i : s) : e i = i := Basis.mk_apply _ _ _
  exact ⟨s,e,fun i => by rw [e0]; exact hd _ i.property,
    fun i => (P.symmetry _ _).symm,fun i j h => by
      rw [e0,e0]
      exact hf _ i.property _ j.property (fun he => h (Subtype.ext he))⟩

end Nilsson.FourMain.Polarized

#print axioms Nilsson.FourMain.Polarized.anisotropic
#print axioms Nilsson.FourMain.Polarized.remove
#print axioms Nilsson.FourMain.Polarized.diagonal
