module

public import Nilsson.SplitOrder
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic.Ring

/-! Label a degree (1,3) regular algebra by a linear root t and
a primitive cubic element c. The cubic field is fixed throughout. -/

@[expose] public section
noncomputable section
namespace Nilsson.Bit
open Module Polynomial IntermediateField
open scoped Classical

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

abbrev Labels (k E : Type*) [Field k] [Field E] [Algebra k E] :=
  k × {c : E // c ∉ Set.range (algebraMap k E)}

def delta (s : Labels k E) := (minpoly k s.2.val).eval s.1

def poly (s : Labels k E) := (X - C s.1) * minpoly k s.2.val

variable [Finite E] (d : finrank k E = 3) (s : Labels k E)

include d

theorem basis_exists : ∃ p : PowerBasis k E, p.gen = s.2.val := by
  have hp : Nat.Prime (finrank k E) := by rw [d]; decide
  have := IntermediateField.isSimpleOrder_of_finrank_prime k E hp
  have ha : IntermediateField.adjoin k ({s.2.val} : Set E) = ⊤ := by
    refine (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left (fun h => ?_)
    apply s.2.property
    have hh := IntermediateField.mem_adjoin_simple_self k s.2.val
    rw [h] at hh
    exact hh
  let pb := IntermediateField.adjoin.powerBasis (IsIntegral.of_finite k s.2.val)
  refine ⟨pb.map ((IntermediateField.equivOfEq ha).trans IntermediateField.topEquiv),?_⟩
  rfl

theorem cubic : (minpoly k s.2.val).natDegree = 3 := by
  obtain ⟨p,hp⟩ := basis_exists d s
  rw [← hp,p.natDegree_minpoly,← p.finrank,d]

omit d in
theorem irreducible : Irreducible (minpoly k s.2.val) :=
  minpoly.irreducible (IsIntegral.of_finite k _)

theorem no_root (x : k) : (minpoly k s.2.val).eval x ≠ 0 :=
  (irreducible s).not_isRoot_of_natDegree_ne_one (by rw [cubic d]; decide)

theorem delta_ne : delta s ≠ 0 := no_root d s _

theorem root_iff (x : k) : (poly s).IsRoot x ↔ x = s.1 := by
  rw [poly,IsRoot,eval_mul,eval_sub,eval_X,eval_C,mul_eq_zero,
    or_iff_left (no_root d s x),sub_eq_zero]

omit d [Finite E] in
theorem derivative : (poly s).derivative.eval s.1 = delta s := by
  simp [poly,delta]

theorem functional : ∃ l : E →ₗ[k] k, l 1 = 0 ∧ l s.2.val = 0 ∧ l (s.2.val ^ 2) = 1 := by
  obtain ⟨p,hp⟩ := basis_exists d s
  have hd := p.finrank.symm.trans d
  let i : Fin p.dim := ⟨0,by omega⟩
  let j : Fin p.dim := ⟨1,by omega⟩
  let m : Fin p.dim := ⟨2,by omega⟩
  have hi : p.basis i = 1 := by rw [p.basis_eq_pow]; exact pow_zero _
  have hj : p.basis j = s.2.val := by rw [p.basis_eq_pow,hp]; exact pow_one _
  have hm : p.basis m = s.2.val ^ 2 := by rw [p.basis_eq_pow,hp]
  have hmi : m ≠ i := fun h => by have : (2 : ℕ) = 0 := congrArg Fin.val h; omega
  have hmj : m ≠ j := fun h => by have : (2 : ℕ) = 1 := congrArg Fin.val h; omega
  refine ⟨p.basis.coord m,?_,?_,?_⟩
  · rw [← hi]
    change p.basis.repr (p.basis i) m = 0
    rw [Basis.repr_self,Finsupp.single_eq_of_ne hmi]
  · rw [← hj]
    change p.basis.repr (p.basis j) m = 0
    rw [Basis.repr_self,Finsupp.single_eq_of_ne hmj]
  rw [← hm]
  change p.basis.repr (p.basis m) m = 1
  rw [Basis.repr_self,Finsupp.single_eq_same]

theorem norm_square (a : E) (ha : a ≠ 0) (h : IsSquare (Algebra.norm k a)) :
    IsSquare a := by
  obtain ⟨x,hx⟩ := h
  have he := FiniteField.algebraMap_norm_eq_pow_sum k E a
  rw [d,hx,map_mul,Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one] at he
  let q := Nat.card k
  obtain ⟨m,hm⟩ : ∃ m, 1 + q + q^2 = 1 + 2*m := by
    have hh : Even (q * (q+1)) := Nat.even_mul_succ_self q
    obtain ⟨m,hm⟩ := hh
    refine ⟨m,?_⟩
    rw [show 1+q+q^2 = 1+q*(q+1) by ring,hm,two_mul]
  change algebraMap k E x * algebraMap k E x = a ^ (1+q+q^2) at he
  rw [hm,pow_add,pow_one,mul_comm 2 m,pow_mul] at he
  refine ⟨algebraMap k E x / a^m,?_⟩
  rw [← pow_two,div_pow,pow_two (algebraMap k E x),he,
    mul_div_cancel_right₀ _ (pow_ne_zero _ (pow_ne_zero _ ha))]

end Nilsson.Bit
end
