module

public import Nilsson.AffineExterior

/-!
The kernel of the graph wedge on formal integral vertices consists
exactly of short edge boundaries. The argument detects each generating
block by an exterior coordinate, including with arbitrary rational scales.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine.Edge
open Module exteriorPower

variable {I : Type*} [DecidableEq I] {s : ℕ}

abbrev Formal (I : Type*) (s : ℕ) := Vertices I (Param s)

def boundaries (I : Type*) [DecidableEq I] (s : ℕ) : Submodule ℤ (Formal I s) :=
  shortRelations (basisVertex I (Param s))

abbrev Presented (I : Type*) [DecidableEq I] (s : ℕ) := Formal I s ⧸ boundaries I s

def present (I : Type*) [DecidableEq I] (s : ℕ) :
    Family I (Param s) (Presented I s) :=
  post (boundaries I s).mkQ (basisVertex I (Param s))

theorem present_rel (I : Type*) [DecidableEq I] (s : ℕ) : Relations (present I s) :=
  quotient_relations _

def graphLinear (I : Type*) [DecidableEq I] (s : ℕ) : Formal I s →ₗ[ℤ] Exterior I s :=
  Finsupp.linearCombination ℤ (fun p => graph I s p.2 p.1)

theorem graph_basis (i : I) (P : Point I s) :
    graphLinear I s (basisVertex I _ i P) = graph I s i P := by
  rw [basisVertex,graphLinear,Finsupp.linearCombination_single,one_smul]

theorem graph_boundaries (I : Type*) [DecidableEq I] (s : ℕ) :
    boundaries I s ≤ LinearMap.ker (graphLinear I s) := by
  rw [boundaries,shortRelations,Submodule.span_le]
  rintro _ ⟨x,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker]
  cases x with
  | axis p a i =>
    rw [shortBoundary,map_sub,graph_basis,graph_basis,(graph_relations I s).axial,sub_self]
  | pair p a i j hij =>
    simp only [shortBoundary,map_sub,map_add,graph_basis,(graph_relations I s).pair i j hij,
      sub_self]

def realize (I : Type*) [DecidableEq I] (s : ℕ) : Presented I s →ₗ[ℤ] Exterior I s :=
  (boundaries I s).liftQ (graphLinear I s) (graph_boundaries I s)

theorem realize_present (I : Type*) [DecidableEq I] (s : ℕ) :
    post (realize I s) (present I s) = graph I s := by
  funext i P
  exact graph_basis i P

def coord (w : Layout I s) : Dual ℚ (Exterior I s) :=
  alternatingMapToDual ℚ (Ambient I s) (s+1) (fun i => LinearMap.proj (w i))

theorem coord_term (w v : Layout I s) : coord w (basisTerm v) =
    Matrix.det (Matrix.of fun i j => if w j = v i then (1:ℚ) else 0) := by
  rw [coord,basisTerm,alternatingMapToDual_apply_ιMulti]
  simp [std,Pi.single_apply]

theorem coord_self (b : Block I (Fin s)) : coord b.layout (basisTerm b.layout) = 1 := by
  rw [coord_term,← Matrix.det_one (n := Fin (s+1))]
  congr 1
  ext i j
  simp [b.layout_inj.eq_iff,Matrix.one_apply,eq_comm]

theorem coord_other (b d : Block I (Fin s)) (hne : ¬ Matches b d) :
    coord b.layout (basisTerm d.layout) = 0 := by
  rw [coord_term,Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have he : ∃ i, b.layout i ≠ d.layout (σ i) := by
    by_contra! h
    apply hne
    rw [matches_iff]
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨σ i,(h i).symm⟩
    rintro ⟨i,rfl⟩
    exact ⟨σ.symm i,by rw [h,σ.apply_symm_apply]⟩
  obtain ⟨i,hi⟩ := he
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]),smul_zero]

def amount (b : Block I (Fin s)) (c : ℤ × ℚ) : ℚ :=
  if b.pairs = [] then (c.1 : ℚ) else c.2

abbrev blockValue (b : Block I (Fin s)) :=
  (present_rel I s).blockMap param b

theorem realize_block (b : Block I (Fin s)) (c : ℤ × ℚ) :
    realize I s (blockValue b c) = amount b c • basisTerm b.layout := by
  change realize I s (contribution param (present I s) b c) = _
  unfold contribution amount
  split
  · next hb =>
    have e : realize I s (present I s b.head 0) = graph I s b.head 0 :=
      graph_basis _ _
    have he : graph I s b.head 0 = basisTerm b.layout := by
      rw [Block.layout,hb]
      exact partial_zero _ []
    rw [map_smul,e,he]
    exact (Int.cast_smul_eq_zsmul ℚ c.1 (basisTerm b.layout)).symm
  next hb =>
    rw [atom,← post_iter,realize_present]
    exact atom_graph b hb c.2

theorem zero_block (b : Block I (Fin s)) (c : ℤ × ℚ) (hc : amount b c = 0) :
    blockValue b c = 0 := by
  change contribution param (present I s) b c = 0
  unfold amount at hc
  by_cases hb : b.pairs = []
  · rw [ite_eq_left hb,Int.cast_eq_zero] at hc
    rw [contribution,ite_eq_left hb,hc,zero_smul]
  rw [ite_eq_right hb] at hc
  have he : contribution param (present I s) b c = contribution param (present I s) b 0 := by
    rw [contribution,contribution,ite_eq_right hb,ite_eq_right hb,hc]; rfl
  rw [he]
  exact map_zero (blockValue b)

theorem present_blocks [Fintype I] (x : Presented I s) :
    x ∈ ⨆ b : Block I (Fin s), (present_rel I s).block param b := by
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  let M := ⨆ b : Block I (Fin s), (present_rel I s).block param b
  change (boundaries I s).mkQ y ∈ M
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact M.zero_mem
  | add a b ha hb => rw [map_add]; exact M.add_mem ha hb
  | single p z =>
    rcases p with ⟨P,i⟩
    rw [← Finsupp.smul_single_one, map_smul]
    exact M.smul_mem z ((present_rel I s).block_mem param (param_span s) i P)

theorem realize_injective [Fintype I] :
    Function.Injective (realize I s) := by
  rw [← LinearMap.ker_eq_bot]
  apply bot_unique
  intro x hx
  rw [Submodule.mem_bot]
  refine separated (realize I s) ((present_rel I s).block param)
    (fun b => (coord b.layout).restrictScalars ℤ) ?_ ?_ x (present_blocks x) hx
  · rintro b _ ⟨c,rfl⟩ hc
    change coord b.layout (realize I s (blockValue b c)) = 0 at hc
    rw [realize_block,map_smul,coord_self,smul_eq_mul,mul_one] at hc
    exact zero_block _ _ hc
  intro b d
  by_cases he : Matches b d
  · exact .inl ((present_rel I s).same_block param d b ⟨he.1.symm,he.2.symm⟩)
  right
  rintro _ ⟨c,rfl⟩
  change coord b.layout (realize I s (blockValue d c)) = 0
  rw [realize_block,map_smul,coord_other _ _ he,smul_zero]

theorem kernel_eq [Fintype I] : LinearMap.ker (graphLinear I s) = boundaries I s := by
  refine le_antisymm ?_ (graph_boundaries _ _)
  intro x hx
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply realize_injective
  rw [map_zero,realize,Submodule.liftQ_apply]
  exact hx

/-- An integral relation among graph wedges is the boundary of
finitely many signed short segments. -/
theorem fill_relation [Fintype I] (x : Formal I s) (hx : graphLinear I s x = 0) :
    ∃ c : Short I (Param s) →₀ ℤ,
      (c.sum fun e z => z • shortBoundary (basisVertex I (Param s)) e) = x := by
  have he := LinearMap.mem_ker.mpr hx
  rw [kernel_eq] at he
  exact Finsupp.mem_span_range_iff_exists_finsupp.mp he

end Nilsson.Affine.Edge
