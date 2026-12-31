module

public import Nilsson.AffineDifferences
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
The degree bound min(s,n−1) in the integral presentation. Moving a
rational factor between two difference slots uses integer multiples
after clearing a denominator. No division in the target is needed.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine.Edge

variable {I S B : Type*} [DecidableEq I] [AddCommGroup S] [Module ℚ S] [AddCommGroup B]

theorem common_den (q : ℚ) (a : S) :
    ∃ b : S, q • a = q.num • b ∧ a = (q.den : ℤ) • b := by
  refine ⟨(q.den : ℚ)⁻¹ • a,?_,?_⟩
  · rw [← Int.cast_smul_eq_zsmul ℚ,smul_smul,← div_eq_mul_inv,Rat.num_div_den]
  rw [← Int.cast_smul_eq_zsmul ℚ,Int.cast_natCast,smul_inv_smul₀]
  exact_mod_cast q.den_ne_zero

def increments : (l : List (I × S)) → Fin l.length → S
  | [] => Fin.elim0
  | (_,a)::l => Fin.cons a (increments l)

omit [Module ℚ S] [AddCommGroup S] [DecidableEq I] in
theorem increments_mem (l : List (I × S)) (t : Fin l.length) :
    ∃ j, (j,increments l t) ∈ l := by
  induction l with
  | nil => exact Fin.elim0 t
  | cons p l ih =>
    rcases p with ⟨i,a⟩
    refine Fin.cases ⟨i,by simp [increments]⟩ (fun u => ?_) t
    obtain ⟨j,hj⟩ := ih u
    exact ⟨j,by simpa [increments] using List.mem_cons_of_mem (i,a) hj⟩

variable {f : Family I S B} (h : Relations f)
include h

omit [Module ℚ S] in
theorem Relations.paired_scale (i j k : I) (a b : S) (l : List (I × S)) (z w : ℤ) :
    iter ((j,z • a)::(k,w • b)::l) (f i) = z • w • iter ((j,a)::(k,b)::l) (f i) := by
  rw [h.iter_scale,iter_perm (List.Perm.swap _ _ _),h.iter_scale,
    iter_perm (List.Perm.swap _ _ _ : ((k,b)::(j,a)::l).Perm _)]

theorem Relations.rational_exchange (i j k : I) (a b : S) (l : List (I × S)) (q : ℚ) :
    iter ((j,q • a)::(k,b)::l) (f i) = iter ((j,a)::(k,q • b)::l) (f i) := by
  obtain ⟨x,hx,ex⟩ := common_den q a
  obtain ⟨y,hy,ey⟩ := common_den q b
  rw [hx,hy,ex,ey,h.paired_scale,h.paired_scale,smul_comm]

theorem Relations.proportional (i j k : I) (a : S) (l : List (I × S)) (q : ℚ) :
    iter ((j,q • a)::(k,a)::l) (f i) = 0 := by
  obtain ⟨x,hx,ex⟩ := common_den q a
  rw [hx,ex,h.paired_scale,iter_push,iter_push,h.repeat_parameter,iter_zero,smul_zero,smul_zero]

theorem Relations.dependent (l : List (I × S)) (i j : I) (a : S)
    (ha : a ∈ Submodule.span ℚ (Set.range (increments l))) :
    iter ((j,a)::l) (f i) = 0 := by
  classical
  suffices ∀ q : ℚ, iter ((j,q • a)::l) (f i) = 0 by simpa using this 1
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t,rfl⟩ := hx
    obtain ⟨k,hk⟩ := increments_mem l t
    intro q
    rw [iter_perm ((List.perm_cons_erase hk).cons _),h.proportional]
  | zero =>
    intro q
    rw [smul_zero,iter_push]
    have he : diff j 0 (f i) = 0 := by funext p; simp [diff,unit]
    rw [he,iter_zero]
  | add x y _ _ hx hy =>
    intro q
    rw [smul_add,h.iter_increment,hx,hy,zero_add]
  | smul c x _ hx =>
    intro q
    rw [smul_smul,hx]

theorem Relations.independent (l : List (I × S)) (i : I) (hn : iter l (f i) ≠ 0) :
    LinearIndependent ℚ (increments l) := by
  induction l with
  | nil =>
    let : IsEmpty (Fin ([] : List (I × S)).length) := ⟨fun i => Fin.elim0 i⟩
    exact linearIndependent_empty_type
  | cons p l ih =>
    rcases p with ⟨j,a⟩
    have e : iter l (f i) ≠ 0 := fun h0 => hn (by rw [iter,h0,diff_zero])
    exact (ih e).finCons (fun he => hn (h.dependent l i j a he))

theorem Relations.degree [Fintype I] [Module.Finite ℚ S] (l : List (I × S)) (i : I)
    (hn : iter l (f i) ≠ 0) :
    l.length ≤ min (Module.finrank ℚ S) (Fintype.card I - 1) := by
  have ha := (h.distinct l i hn).1.length_le_card
  have hb := (h.independent l i hn).fintype_card_le_finrank
  simp only [List.length_cons,List.length_map] at ha
  rw [Fintype.card_fin] at hb
  omega

variable [Fintype I] [Module.Finite ℚ S]

def sweep (p : I → S) := (Finset.univ : Finset I).toList.map fun i => (i,p i)

omit h [Module.Finite ℚ S] [Module ℚ S] in
theorem sweep_sum (p : I → S) : ((sweep p).map step).sum = p := by
  rw [sweep,List.map_map,Finset.sum_map_toList]
  funext i
  simp [step,unit,Finset.sum_apply,Pi.single_apply]

theorem Relations.truncated (p : I → S) (i : I) :
    f i p = ((sweep p).sublists'.map fun l =>
      if l.length ≤ min (Module.finrank ℚ S) (Fintype.card I - 1) then iter l (f i) 0 else 0).sum := by
  have he := expansion (sweep p) (f i) 0
  rw [sweep_sum,zero_add] at he
  rw [he]
  congr 1
  apply List.map_congr_left
  intro l _
  split
  · rfl
  next h' =>
    have hz : iter l (f i) = 0 := Classical.byContradiction fun hn => h' (h.degree l i hn)
    rw [hz,Pi.zero_apply]

/-- Every solution of the axial and two-coordinate relations is
determined by the differences at zero up to the stated order. -/
theorem Relations.uniqueness {g : Family I S B} (hg : Relations g)
    (he : ∀ i (l : List (I × S)), l.length ≤ min (Module.finrank ℚ S) (Fintype.card I - 1) →
      iter l (f i) 0 = iter l (g i) 0) : f = g := by
  funext i p
  rw [h.truncated p i,hg.truncated p i]
  congr 1
  apply List.map_congr_left
  intro l _
  split
  · exact he _ _ (by assumption)
  rfl

end Nilsson.Affine.Edge
