module

public import Nilsson.AffineSurjection

/-!
Equivariance of graph wedges before quotienting by the edge relations.
An arbitrary integer matrix acts on the tangent lattice. The translation
is a rational matrix in the fixed parameter basis.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine.Edge
open Module exteriorPower

variable {I : Type*} [DecidableEq I] [Fintype I] {s : ℕ}

structure AffineMap (I : Type*) (s : ℕ) where
  matrix : I → I → ℤ
  shift : Point I s

def headMap (v : Fin s → Ambient I s) : Ambient I s →ₗ[ℚ] Exterior I s :=
  (ιMulti ℚ (s+1) (M := Ambient I s)).toMultilinearMap.toLinearMap (Fin.cons 0 v) 0

omit [DecidableEq I] [Fintype I] in
theorem headMap_apply (v : Fin s → Ambient I s) (x : Ambient I s) :
    headMap v x = blade x v := by
  change ιMulti ℚ (s+1) (Function.update (Fin.cons 0 v) 0 x) = _
  rw [blade]
  congr 1
  funext t
  exact Fin.cases (by simp) (fun u => by simp) t

def tangentVertex (P : Point I s) (d : I → ℤ) := symbol (basisVertex I (Param s)) P d

theorem graph_tangent (P : Point I s) (d : I → ℤ) :
    graphLinear I s (tangentVertex P d) =
      blade (∑ i, d i • std (Sum.inl i : Letters I s)) (col P) := by
  rw [← headMap_apply,tangentVertex,symbol,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,map_zsmul,graph_basis,headMap_apply]
  rfl

theorem mass_tangent (P : Point I s) (d : I → ℤ) : mass I s (tangentVertex P d) = d := by
  rw [tangentVertex,symbol,map_sum]
  funext i
  simp [Finset.sum_apply,mass_basis,Pi.single_apply]

namespace AffineMap

variable (A : AffineMap I s)

def point (P : Point I s) : Point I s :=
  fun i t => (∑ j, (A.matrix i j : ℚ) * P j t) + A.shift i t

def extend : Ambient I s →ₗ[ℚ] Ambient I s := LinearMap.pi fun l =>
  match l with
  | .inl i => (∑ j, (A.matrix i j : ℚ) • LinearMap.proj (.inl j : Letters I s)) +
      ∑ t, A.shift i t • LinearMap.proj (.inr t : Letters I s)
  | .inr t => LinearMap.proj (.inr t)

def exterior := exteriorPower.map (s+1) A.extend

def transport : Formal I s →ₗ[ℤ] Formal I s :=
  Finsupp.linearCombination ℤ (fun p => tangentVertex (A.point p.1) (fun j => A.matrix j p.2))

omit [DecidableEq I] in
theorem transport_basis (P : Point I s) (i : I) :
    A.transport (basisVertex I _ i P) =
      tangentVertex (A.point P) (fun j => A.matrix j i) := by
  rw [transport,basisVertex,Finsupp.linearCombination_single,one_smul]

theorem extend_basis (i : I) :
    A.extend (std (.inl i)) = ∑ j, A.matrix j i • std (.inl j : Letters I s) := by
  funext a
  cases a <;> simp [extend,LinearMap.pi_apply,LinearMap.sum_apply,Finset.sum_apply,
    std,Pi.single_apply,mul_ite]

omit [DecidableEq I] in
theorem extend_col (P : Point I s) (u : Fin s) :
    A.extend (col P u) = col (A.point P) u := by
  funext a
  cases a <;> simp [extend,LinearMap.pi_apply,LinearMap.sum_apply,col,point,mul_ite]

theorem exterior_graph (P : Point I s) (i : I) :
    A.exterior (graph I s i P) =
      graphLinear I s (A.transport (basisVertex I _ i P)) := by
  rw [transport_basis,graph_tangent,exterior,graph,blade,blade,map_apply_ιMulti]
  congr 1
  funext t
  exact Fin.cases (A.extend_basis i) (fun u => A.extend_col P u) t

theorem equivariant (x : Formal I s) :
    A.exterior (graphLinear I s x) = graphLinear I s (A.transport x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | single p z =>
    rcases p with ⟨P,i⟩
    rw [← Finsupp.smul_single_one]
    change A.exterior (graphLinear I s (z • basisVertex I _ i P)) =
      graphLinear I s (A.transport (z • basisVertex I _ i P))
    simp only [map_zsmul,graph_basis,A.exterior_graph]

theorem mass_transport (x : Formal I s) (i : I) :
    mass I s (A.transport x) i = ∑ j, A.matrix i j * mass I s x j := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add,Pi.add_apply,mul_add,Finset.sum_add_distrib,hx,hy]
  | single p z =>
    rcases p with ⟨P,j⟩
    rw [← Finsupp.smul_single_one]
    change mass I s (A.transport (z • basisVertex I _ j P)) i =
      ∑ k, A.matrix i k * mass I s (z • basisVertex I _ j P) k
    simp [A.transport_basis,mass_tangent,mass_basis,Pi.single_apply,mul_ite,mul_comm]

end AffineMap
end Nilsson.Affine.Edge
