module

public import Nilsson.FourSharpLattice
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Module.BigOperators

/-! # The pair-sum example of finite index -/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp.Lattice

open Finset
open scoped Classical

variable {I : Type*} [Fintype I]

def pairs (I : Type*) : AddSubgroup (X I) :=
  AddSubgroup.closure {m | ∃ i j : I, i ≠ j ∧ basis i + basis j = m}

def parity (I : Type*) [Fintype I] : X I →+ ZMod 2 where
  toFun m := ((∑ i, m i : ℤ) : ZMod 2)
  map_zero' := by simp
  map_add' x y := by simp [sum_add_distrib]

theorem parity_basis (i : I) : parity I (basis i) = 1 := by
  change ((∑ j, basis i j : ℤ) : ZMod 2) = 1
  simp [basis]

theorem pair_even (I : Type*) [Fintype I] : pairs I ≤ (parity I).ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨i,j,_,rfl⟩
  change parity I (basis i + basis j) = 0
  rw [map_add,parity_basis,parity_basis]
  decide

omit [Fintype I] in
theorem pair_in {i j : I} (h : i ≠ j) : basis i + basis j ∈ pairs I :=
  AddSubgroup.subset_closure ⟨i,j,h,rfl⟩

theorem pair_sub (hc : 3 ≤ Fintype.card I) (i j : I) : basis i - basis j ∈ pairs I := by
  have ha : #{i,j} < Fintype.card I := by
    have hh := card_insert_le i ({j} : Finset I)
    rw [card_singleton] at hh
    omega
  obtain ⟨k,_,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show #{i,j} < (univ : Finset I).card by rw [card_univ]; exact ha)
  simp only [mem_insert,mem_singleton,not_or] at hn
  have h := (pairs I).sub_mem (pair_in (Ne.symm hn.1)) (pair_in (Ne.symm hn.2))
  rwa [add_sub_add_right_eq_sub] at h

theorem pair_double (hc : 3 ≤ Fintype.card I) (i : I) : basis i + basis i ∈ pairs I := by
  obtain ⟨j,_,hn⟩ := exists_mem_notMem_of_card_lt_card
    (show #{i} < (univ : Finset I).card by rw [card_singleton,card_univ]; omega)
  have he : j ≠ i := fun e => hn (mem_singleton.mpr e)
  have h := (pairs I).add_mem (pair_in he.symm) (pair_sub hc i j)
  rwa [add_assoc,add_comm (basis j),sub_add_cancel] at h

theorem pair_kernel (hc : 3 ≤ Fintype.card I) : pairs I = (parity I).ker := by
  apply le_antisymm (pair_even _)
  intro m hm
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  change ((∑ i, m i : ℤ) : ZMod 2) = 0 at hm
  obtain ⟨c,hc'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm
  have hv : (∑ i, m i • (basis i - basis a)) ∈ pairs I :=
    (pairs I).sum_mem fun i _ => (pairs I).zsmul_mem (pair_sub hc i a) _
  have hs : m = ∑ i, m i • basis i := by
    funext j
    rw [Finset.sum_apply]
    simp [Pi.smul_apply,basis]
  have hw : (∑ i, m i) • basis a = c • (basis a + basis a) := by
    rw [hc',mul_comm,mul_smul]
    norm_num [two_smul]
  simp_rw [smul_sub] at hv
  rw [sum_sub_distrib,← hs,← sum_smul,hw] at hv
  have h := (pairs I).add_mem hv ((pairs I).zsmul_mem (pair_double hc a) c)
  rwa [sub_add_cancel] at h

theorem pair_index (hc : 3 ≤ Fintype.card I) : (pairs I).index = 2 := by
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  have hs : Function.Surjective (parity I) := by
    intro x
    refine ⟨x.val • basis a,?_⟩
    rw [map_nsmul,parity_basis,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
  rw [pair_kernel hc,AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr hs,
    AddSubgroup.card_top,Nat.card_eq_fintype_card,ZMod.card]

end Nilsson.FourSharp.Lattice

#print axioms Nilsson.FourSharp.Lattice.pair_kernel
#print axioms Nilsson.FourSharp.Lattice.pair_index
