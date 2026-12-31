module

public import Nilsson.AffineInjection

/-!
The actual integral exterior presentation Dℤ. We extract the top
parameter coefficient and prove surjectivity onto its integral preimage.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine.Edge
open Module exteriorPower

variable {I : Type*} [DecidableEq I] {s : ℕ}

def tip (s : ℕ) (i : I) : Block I (Fin s) := ⟨i,[],by simp,by simp⟩

def projection (I : Type*) [DecidableEq I] (s : ℕ) :
    Exterior I s →ₗ[ℚ] (I → ℚ) := LinearMap.pi fun i => coord (tip s i).layout

theorem projection_graph (i j : I) (P : Point I s) :
    projection I s (graph I s j P) i = if i = j then 1 else 0 := by
  rw [projection,LinearMap.pi_apply,graph,blade,coord,alternatingMapToDual_apply_ιMulti,
    near_identity_det _ 0]
  · change std (.inl j : Letters I s) (.inl i) = _
    simp [std,Pi.single_apply]
  intro a b
  refine Fin.cases (by simp) (fun u _ => ?_) a
  refine Fin.cases ?_ (fun t => ?_) b
  · change std (.inl j : Letters I s) (.inr u) = _
    simp [std]
  change col P t (.inr u) = _
  simp [col]

def mass (I : Type*) (s : ℕ) : Formal I s →ₗ[ℤ] (I → ℤ) := by
  classical
  exact Finsupp.linearCombination ℤ (fun p => Pi.single p.2 1)

theorem mass_basis (i : I) (P : Point I s) :
    mass I s (basisVertex I _ i P) = Pi.single i 1 := by
  funext j
  rw [basisVertex,mass,Finsupp.linearCombination_single,one_smul]
  by_cases h : j = i <;> simp [h]

theorem projection_linear (x : Formal I s) (i : I) :
    projection I s (graphLinear I s x) i = (mass I s x i : ℚ) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => simp only [map_add,Pi.add_apply,hy,hz,Int.cast_add]
  | single p z =>
    rcases p with ⟨P,j⟩
    rw [← Finsupp.smul_single_one]
    change projection I s (graphLinear I s (z • basisVertex I _ j P)) i =
      (mass I s (z • basisVertex I _ j P) i : ℚ)
    rw [map_zsmul (graphLinear I s),map_zsmul (mass I s),graph_basis,mass_basis,map_zsmul,Pi.smul_apply,Pi.smul_apply,
      projection_graph]
    by_cases h : i = j <;> simp [h]

def Integral (x : Exterior I s) : Prop :=
  ∃ d : I → ℤ, ∀ i, projection I s x i = (d i : ℚ)

theorem graph_integral (x : Formal I s) : Integral (graphLinear I s x) :=
  ⟨mass I s x,projection_linear x⟩

variable [Fintype I]

theorem block_span (I : Type*) [Fintype I] [DecidableEq I] (s : ℕ) :
    Submodule.span ℚ (Set.range fun b : Block I (Fin s) => basisTerm b.layout) = ⊤ := by
  have he : Submodule.span ℚ (Set.range (std (I := I) (s := s))) = ⊤ := by
    have e : (std (I := I) (s := s)) =
        (Pi.basisFun ℚ (Letters I s) : Letters I s → Ambient I s) := by
      funext a
      simp [Pi.basisFun_apply,std]
    rw [e,Basis.span_eq]
  apply top_unique
  rw [← ιMulti_span_of_span ℚ (s+1) _ he,Submodule.span_le]
  rintro _ ⟨v,hv,rfl⟩
  choose w hw using fun i => hv (Set.mem_range_self i)
  by_cases h : Function.Injective v
  · have hin : Function.Injective w := by
      intro i j e
      exact h (by rw [← hw,← hw j,e])
    obtain ⟨b,σ,e⟩ := layout_sort w hin
    rw [show v = (std ∘ b.layout) ∘ σ by rw [← show std ∘ w = v from funext hw,e]; rfl,
      (ιMulti ℚ _ (M := Ambient I s)).map_perm,Units.smul_def,
      ← Int.cast_smul_eq_zsmul ℚ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b,rfl⟩)
  rw [(ιMulti ℚ _ (M := Ambient I s)).map_eq_zero_of_not_injective _ h]
  exact Submodule.zero_mem _

def removeTop (I : Type*) [Fintype I] [DecidableEq I] (s : ℕ) :
    Exterior I s →ₗ[ℚ] Exterior I s where
  toFun := fun x => x - ∑ i, projection I s x i • graph I s i 0
  map_add' := by
    intro x y
    simp only [map_add,Pi.add_apply,add_smul,Finset.sum_add_distrib,add_sub_add_comm]
  map_smul' := by
    intro c x
    simp only [map_smul,Pi.smul_apply,smul_sub,Finset.smul_sum,smul_smul,smul_eq_mul]
    rfl

theorem remove_tip (i : I) : removeTop I s (graph I s i 0) = 0 := by
  change _ - ∑ j, projection I s (graph I s i 0) j • graph I s j 0 = 0
  simp [projection_graph,ite_smul]

theorem remove_positive (b : Block I (Fin s)) (hb : b.pairs ≠ []) :
    removeTop I s (basisTerm b.layout) = basisTerm b.layout := by
  have he (i : I) : projection I s (basisTerm b.layout) i = 0 := by
    apply coord_other (tip s i) b
    intro h
    exact hb (by simpa using h.2.nil_eq.symm)
  change _ - ∑ i, projection I s (basisTerm b.layout) i • graph I s i 0 = _
  simp [he]

theorem remove_in_range (x : Exterior I s) :
    removeTop I s x ∈ LinearMap.range (graphLinear I s) := by
  let M := LinearMap.range (graphLinear I s)
  have hx : x ∈ Submodule.span ℚ (Set.range fun b : Block I (Fin s) => basisTerm b.layout) :=
    by rw [block_span]; trivial
  suffices ∀ c : ℚ, c • removeTop I s x ∈ M by simpa only [one_smul,M] using this 1
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b,rfl⟩ := hx
    intro c
    change c • removeTop I s (basisTerm b.layout) ∈ M
    by_cases h : b.pairs = []
    · have he : basisTerm b.layout = graph I s b.head 0 := by
        rw [Block.layout,h]
        exact (partial_zero _ []).symm
      rw [he,remove_tip,smul_zero]
      exact M.zero_mem
    rw [remove_positive _ h]
    obtain ⟨v,hv⟩ := Submodule.Quotient.mk_surjective _ (blockValue b (0,c))
    refine ⟨v,?_⟩
    have he := realize_block b (0,c)
    rw [← hv,realize,Submodule.liftQ_apply,amount,ite_eq_right h] at he
    exact he
  | zero => intro c; simp
  | add x y _ _ hx hy =>
    intro c
    rw [map_add,smul_add]
    exact M.add_mem (hx c) (hy c)
  | smul a x _ hx =>
    intro c
    rw [map_smul,smul_smul]
    exact hx _

theorem graph_range (x : Exterior I s) :
    x ∈ LinearMap.range (graphLinear I s) ↔ Integral x := by
  constructor
  · rintro ⟨v,rfl⟩
    exact graph_integral v
  rintro ⟨d,hd⟩
  have hh : ∑ i, projection I s x i • graph I s i 0 ∈ LinearMap.range (graphLinear I s) := by
    apply Submodule.sum_mem
    intro i _
    rw [hd]
    refine ⟨d i • basisVertex I _ i 0,?_⟩
    rw [map_smul,graph_basis]
    exact (Int.cast_smul_eq_zsmul ℚ _ _).symm
  have hi := (LinearMap.range (graphLinear I s)).add_mem (remove_in_range x) hh
  change x - _ + _ ∈ _ at hi
  rwa [sub_add_cancel] at hi

def lattice (I : Type*) [DecidableEq I] (s : ℕ) : Submodule ℤ (Exterior I s) :=
  LinearMap.range (graphLinear I s)

def presentationEquiv (I : Type*) [Fintype I] [DecidableEq I] (s : ℕ) :
    Presented I s ≃ₗ[ℤ] lattice I s :=
  (Submodule.quotEquivOfEq _ _ kernel_eq.symm).trans (graphLinear I s).quotKerEquivRange

theorem presentation_mk (x : Formal I s) :
    (presentationEquiv I s (Submodule.Quotient.mk x)).val = graphLinear I s x := by
  rfl

end Nilsson.Affine.Edge
