module

public import Nilsson.AffineLattice
import Mathlib.Tactic.Ring

/-!
The effective-curve argument from the end of th:latefull.
Only horizontal edge data are needed. We derive the period Gram
identity from vertex balancing and the displacement equations.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine

variable {m : ℕ} {E Vtx : Type*} [Fintype E] [Fintype Vtx] [DecidableEq Vtx]

/-- Horizontal coordinates of an oriented balanced graph. Positions
are chosen lifts of vertices. The integer shift accounts for the deck
translation needed when following an edge from its initial point. -/
structure Graph (m : ℕ) (E Vtx : Type*) [Fintype E] [DecidableEq Vtx] where
  src : E → Vtx
  dst : E → Vtx
  pos : Vtx → Fin m → ℝ
  length : E → ℝ
  weight : E → ℤ
  slope : E → Fin m → ℤ
  shift : E → Fin m → ℤ
  positive : ∀ e, 0 < length e
  disp : ∀ e i, length e * slope e i = pos (dst e) i - pos (src e) i + shift e i
  balance : ∀ v j, (∑ e, if dst e = v then weight e * slope e j else 0) =
    ∑ e, if src e = v then weight e * slope e j else 0

namespace Graph

variable (A : Graph m E Vtx)

def period (i j : Fin m) :=
  ∑ e, A.shift e i * (A.weight e * A.slope e j)

/-- Pairing vertex balance with an arbitrary real function. -/
theorem conservation (φ : Vtx → ℝ) (j : Fin m) :
    ∑ e, φ (A.dst e) * (A.weight e * A.slope e j : ℤ) =
      ∑ e, φ (A.src e) * (A.weight e * A.slope e j : ℤ) := by
  have he (f : E → Vtx) :
      ∑ e, φ (f e) * (A.weight e * A.slope e j : ℤ) =
        ∑ v, φ v * ((∑ e, if f e = v then A.weight e * A.slope e j else 0 : ℤ) : ℝ) := by
    simp only [Int.cast_sum,Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp [apply_ite]
  rw [he A.dst,he A.src]
  simp only [A.balance]

/-- In particular, the entire period tensor is a signed sum of
rank-one matrices, with the given weights and lengths. -/
theorem gram (i j : Fin m) :
    (A.period i j : ℝ) = ∑ e, A.length e * A.weight e * A.slope e i * A.slope e j := by
  have hc := A.conservation (fun v => A.pos v i) j
  have he (e : E) :
      A.length e * A.weight e * A.slope e i * A.slope e j =
      A.pos (A.dst e) i * (A.weight e * A.slope e j : ℤ) -
      A.pos (A.src e) i * (A.weight e * A.slope e j : ℤ) +
      ((A.shift e i * (A.weight e * A.slope e j) : ℤ) : ℝ) := by
    rw [mul_right_comm (A.length e) (A.weight e : ℝ),A.disp]
    push_cast
    ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,hc,sub_self,zero_add,
    period,Int.cast_sum]

theorem all_slopes_zero (hw : ∀ e, 0 < A.weight e) (h : ∀ i, A.period i i = 0) :
    ∀ e i, A.slope e i = 0 := by
  intro e i
  let f (t : E) := A.length t * A.weight t * (A.slope t i : ℝ)^2
  have hp (t : E) : 0 < A.length t * (A.weight t : ℝ) :=
    mul_pos (A.positive _) (by exact_mod_cast hw t)
  have he : ∑ t, f t = 0 := by
    rw [← Int.cast_zero (R := ℝ),← h i, A.gram]
    simp only [f,sq,mul_assoc]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (fun t _ => mul_nonneg (hp t).le (sq_nonneg (A.slope t i : ℝ)))).mp he e (Finset.mem_univ _)
  have hs := (mul_eq_zero.mp hz).resolve_left (hp e).ne'
  exact_mod_cast sq_eq_zero_iff.mp hs

def edge (v w : Vtx) : Prop := ∃ e, A.src e = v ∧ A.dst e = w

omit [Fintype Vtx] in
theorem fiber (hz : ∀ e i, A.slope e i = 0) {v w : Vtx} (hc : Relation.EqvGen A.edge v w) :
    ∀ i, ∃ n : ℤ, A.pos w i = A.pos v i + n := by
  intro i
  induction hc with
  | rel v w h =>
    obtain ⟨e,rfl,rfl⟩ := h
    have he := A.disp e i
    rw [hz,Int.cast_zero,mul_zero] at he
    refine ⟨-A.shift e i,?_⟩
    rw [Int.cast_neg,← sub_eq_add_neg,eq_sub_iff_add_eq]
    rw [← sub_eq_zero, add_sub_right_comm]
    exact he.symm
  | refl => exact ⟨0,by simp⟩
  | symm v w _ ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨-n,by rw [h,Int.cast_neg,add_neg_cancel_right]⟩
  | trans v w z _ _ ih ih' =>
    obtain ⟨n,h⟩ := ih
    obtain ⟨t,ht⟩ := ih'
    exact ⟨n+t,by rw [ht,h,Int.cast_add,add_assoc]⟩

/-- It suffices to identify the diagonal horizontal periods with J.
The comparison with geometric homology is an explicit hypothesis. -/
theorem effective_fibers (hw : ∀ e, 0 < A.weight e) (q : TangentH1 ℤ m)
    (hp : ∀ i, A.period i i = Jn (normalEquiv ℤ m q) i i)
    (hl : ClassLift (· = 0) (rationalize q)) :
    (∀ e i, A.slope e i = 0) ∧ ∀ v w, Relation.EqvGen A.edge v w →
      ∀ i, ∃ n : ℤ, A.pos w i = A.pos v i + n := by
  have hj := ((wholeSpace_iff q).mp ((integral_whole_iff q).mpr hl)).2
  have hz := A.all_slopes_zero hw (fun i => (hp i).trans (hj i i))
  exact ⟨hz,fun _ _ h => A.fiber hz h⟩

end Graph
end Nilsson.Affine
