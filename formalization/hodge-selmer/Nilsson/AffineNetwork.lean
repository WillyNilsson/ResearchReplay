module

public import Nilsson.AffineMotion
import Mathlib.Tactic.Abel

/-!
Straight edges and changes of developing chart generate a finite path
description of a rational weighted graph on the affine torus. The sum
of their projected cubical coefficients has an explicit closed exterior
lift whenever the tangent coefficients balance at each vertex.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine

open Module exteriorPower Letter

variable {m : ℕ}

def projectMap (m : ℕ) : Chain m →ₗ[ℚ] Cells ℚ m where
  toFun := project
  map_add' := by
    intro A B
    funext p
    have e : rowAt (A+B) p.1 = rowAt A p.1 + rowAt B p.1 := by cases p.1 <;> rfl
    simp only [project,Pi.add_apply,e,map_add]
  map_smul' := by
    intro c A
    funext p
    have e : rowAt (c • A) p.1 = c • rowAt A p.1 := by cases p.1 <;> rfl
    simp only [project,Pi.smul_apply,e,map_smul]
    rfl

def put (l : Axis m) (v : Tangent ℚ m) : Cells ℚ m :=
  fun p => if p.1 = l then v p.2 else 0

theorem project_onG (P : Columns m) (x : N m) (i : Fin m) (v : Tangent ℚ m) :
    project (onG i (graphMap P x v)) = put (g i) v := by
  funext p
  rcases p with ⟨j|j,t⟩
  · by_cases hj : j = i
    · subst j
      simp only [project,put,rowAt,onG,Pi.single_eq_same,ite_true]
      exact graph_projection P x v t
    simp [project,put,rowAt,onG,hj,g]
  simp [project,put,rowAt,onG,g]

theorem project_onK (P : Columns m) (x : N m) (i : Fin m) (v : Tangent ℚ m) :
    project (onK i (graphMap P x v)) = put (k i) v := by
  funext p
  rcases p with ⟨j|j,t⟩
  · simp [project,put,rowAt,onK,k]
  by_cases hj : j = i
  · subst j
    simp only [project,put,rowAt,onK,Pi.single_eq_same,ite_true]
    exact graph_projection P x v t
  simp [project,put,rowAt,onK,hj,k]

/-- Endpoints include the transported tangent coefficient. A chart
change contributes precisely one row to the tangent cubical chain.
Reversal undoes the change with the opposite cubical sign. -/
inductive Route (τ : Fin m → ℝ) :
    N m → Tangent ℚ m → N m → Tangent ℚ m → Cells ℚ m → Prop
  | move (x t v) : Route τ x v (straight x t v) v 0
  | horizontal (i x v) : Route τ x v (deckG τ i x) (shiftG i v) (put (g i) v)
  | vertical (i x v) : Route τ x v (deckK i x) v (put (k i) v)
  | reverse {x y v w A} : Route τ x v y w A → Route τ y w x v (-A)
  | concat {x y z v w u A B} : Route τ x v y w A → Route τ y w z u B →
      Route τ x v z u (A+B)

theorem Route.lift {τ : Fin m → ℝ} {P : Columns m} (hp : Retracts τ P)
    {x y : N m} {v w : Tangent ℚ m} {A : Cells ℚ m} (h : Route τ x v y w A) :
    ∃ B : Chain m, projectMap m B = A ∧
      boundary B = graphMap P y w - graphMap P x v := by
  induction h with
  | move x t v => exact ⟨0,map_zero _,by rw [graph_straight,sub_self,boundary_zero]⟩
  | horizontal i x v =>
    refine ⟨onG i (graphMap P x v),project_onG _ _ _ _,?_⟩
    rw [boundary_G,dg,LinearMap.sub_apply,LinearMap.id_apply,graph_G hp]
  | vertical i x v =>
    refine ⟨onK i (graphMap P x v),project_onK _ _ _ _,?_⟩
    rw [boundary_K,dk,LinearMap.sub_apply,LinearMap.id_apply,graph_K hp]
  | reverse _ ih =>
    obtain ⟨B,hB,eB⟩ := ih
    refine ⟨0-B,by rw [map_sub,map_zero,hB,zero_sub],?_⟩
    rw [boundary_sub,boundary_zero,eB,zero_sub,neg_sub]
  | concat _ _ ih ih' =>
    obtain ⟨B,hB,eB⟩ := ih
    obtain ⟨C,hC,eC⟩ := ih'
    refine ⟨B+C,by rw [map_add,hB,hC],?_⟩
    rw [boundary_add,eB,eC]
    abel

variable {E Vtx : Type*} [Fintype E] [Fintype Vtx] [DecidableEq Vtx]

/-- At each vertex the two sums of tangent coefficients agree in its
chosen chart. No relation is imposed on the graph columns themselves. -/
structure Network (τ : Fin m → ℝ) (E Vtx : Type*) [Fintype E] [DecidableEq Vtx] where
  src : E → Vtx
  dst : E → Vtx
  point : Vtx → N m
  initial : E → Tangent ℚ m
  terminal : E → Tangent ℚ m
  chain : E → Cells ℚ m
  route : ∀ a, Route τ (point (src a)) (initial a) (point (dst a)) (terminal a) (chain a)
  balance : ∀ z, (∑ a, if dst a = z then terminal a else 0) =
    ∑ a, if src a = z then initial a else 0

namespace Network
variable {τ : Fin m → ℝ} (B : Network τ E Vtx)

theorem cancellation (P : Columns m) :
    ∑ a, graphMap P (B.point (B.dst a)) (B.terminal a) =
      ∑ a, graphMap P (B.point (B.src a)) (B.initial a) := by
  have he (f : E → Vtx) (v : E → Tangent ℚ m) :
      ∑ a, graphMap P (B.point (f a)) (v a) =
        ∑ z, graphMap P (B.point z) (∑ a, if f a = z then v a else 0) := by
    simp only [map_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp [apply_ite]
  rw [he B.dst,he B.src]
  simp only [B.balance]

theorem closed_chain (hτ : LinearIndependent ℚ (parameters τ)) :
    ∃ C : Chain m, project C = ∑ a, B.chain a ∧ boundary C = 0 := by
  obtain ⟨P,hP⟩ := retraction_exists τ hτ
  choose L hL eL using fun a => (B.route a).lift hP
  refine ⟨∑ a, L a,?_,?_⟩
  · change projectMap _ _ = _
    simp only [map_sum,hL]
  rw [boundary_sum]
  simp only [eL,Finset.sum_sub_distrib,B.cancellation,sub_self]

theorem cycle (hτ : LinearIndependent ℚ (parameters τ)) :
    ∑ a, B.chain a ∈ cycles ℚ m := by
  obtain ⟨C,hC,eC⟩ := B.closed_chain hτ
  rw [← hC]
  have hs : Survives 2 C := ⟨0,(higher _).zero_mem,by simp [eC]⟩
  exact (Survives.tests le_rfl hs).diagonal

theorem no_horizontal (hτ : LinearIndependent ℚ (parameters τ)) (j t : Fin m) :
    (∑ a, B.chain a) (g j,g t) = 0 := by
  obtain ⟨C,hC,eC⟩ := B.closed_chain hτ
  rw [← hC]
  have hs : Lifts C := ⟨0,(higher _).zero_mem,by simp [eC]⟩
  exact hs.no_horizontal j t

theorem class_lift (hτ : LinearIndependent ℚ (parameters τ)) (q : TangentH1 ℚ m)
    (hc : ∑ a, B.chain a ∈ cycles ℚ m)
    (hq : Submodule.Quotient.mk (⟨∑ a, B.chain a,hc⟩ : cycles ℚ m) = q) :
    ClassLift (· = 0) q := by
  obtain ⟨C,hC,eC⟩ := B.closed_chain hτ
  refine ⟨C,by rw [hC]; exact hc,?_,eC⟩
  exact (congrArg Submodule.Quotient.mk (Subtype.ext hC)).trans hq

theorem excludes_final (hτ : LinearIndependent ℚ (parameters τ))
    (j : Fin m) (hj : j.val+1 = m) (c : ℤ) (hc : c ≠ 0)
    (hcy : ∑ a, B.chain a ∈ cycles ℚ m) :
    Submodule.Quotient.mk (⟨∑ a, B.chain a,hcy⟩ : cycles ℚ m) ≠
      rationalize (c • generator j hj) := by
  intro he
  have hl := (integral_whole_iff _).mpr (B.class_lift hτ _ hcy he)
  rw [wholeSpace,generator_survival _ _ _ hc] at hl
  omega

theorem excludes_rational (hτ : LinearIndependent ℚ (parameters τ))
    (j : Fin m) (c : ℚ) (hc : c ≠ 0) (hj : project (c • single j j) ∈ cycles ℚ m)
    (hcy : ∑ a, B.chain a ∈ cycles ℚ m) :
    Submodule.Quotient.mk (⟨∑ a, B.chain a,hcy⟩ : cycles ℚ m) ≠
      tangentClass (c • single j j) hj := by
  intro he
  have hl := B.class_lift hτ _ hcy he
  rw [class_full_iff,tangentClass,normalEquiv_mk] at hl
  have hz := hl.2 j j
  change Jn (readCycle _ hj) j j = 0 at hz
  rw [read_J,J_smul,J_single,mul_one] at hz
  exact hc hz

end Network
end Nilsson.Affine
