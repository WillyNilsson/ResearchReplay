module

public import Nilsson.AffineTransport

/-!
The integral lifting criterion on finite one-vertex chains. A balanced
realization gives actual signed short segments and the vertex labels
glued by each loop, with equality of every tangent coordinate at every
vertex. Rational closed exterior coefficients are necessary and sufficient.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine.Edge
open Module exteriorPower

variable {I L : Type*} [DecidableEq I] [Fintype I] [Fintype L] {s : ℕ}

def liftedBoundary (A : L → AffineMap I s) (x : L → Exterior I s) :=
  ∑ l, ((A l).exterior (x l) - x l)

def Liftable (A : L → AffineMap I s) (d : L → I → ℤ) : Prop :=
  ∃ x : L → Exterior I s, liftedBoundary A x = 0 ∧
    ∀ l i, projection I s (x l) i = (d l i : ℚ)

def demand (A : L → AffineMap I s) (Y : L → Formal I s) :=
  ∑ l, (Y l - (A l).transport (Y l))

abbrev Segments (I : Type*) (s : ℕ) := Short I (Param s) →₀ ℤ

def segmentBoundary (I : Type*) [DecidableEq I] (s : ℕ) : Segments I s →ₗ[ℤ] Formal I s :=
  Finsupp.linearCombination ℤ (shortBoundary (basisVertex I (Param s)))

def Balanced (A : L → AffineMap I s) (d : L → I → ℤ) : Prop :=
  ∃ (Y : L → Formal I s) (c : Segments I s),
    (∀ l, mass I s (Y l) = d l) ∧ segmentBoundary I s c = demand A Y

omit [Fintype I] in
theorem segment_zero (c : Segments I s) :
    graphLinear I s (segmentBoundary I s c) = 0 := by
  apply LinearMap.mem_ker.mp
  apply graph_boundaries
  exact Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c,rfl⟩

theorem graph_demand (A : L → AffineMap I s) (Y : L → Formal I s) :
    graphLinear I s (demand A Y) = - liftedBoundary A (fun l => graphLinear I s (Y l)) := by
  simp only [demand,liftedBoundary,map_sum,map_sub,← AffineMap.equivariant,
    ← Finset.sum_neg_distrib,neg_sub]

theorem realize_lift {A : L → AffineMap I s} {d : L → I → ℤ}
    (h : Liftable A d) : Balanced A d := by
  obtain ⟨x,hx,hp⟩ := h
  choose Y hY using fun l => (graph_range (x l)).mpr ⟨d l,hp l⟩
  have he : graphLinear I s (demand A Y) = 0 := by
    rw [graph_demand]
    simp only [hY,hx,neg_zero]
  obtain ⟨c,hc⟩ := fill_relation _ he
  refine ⟨Y,c,?_,hc⟩
  intro l
  funext i
  apply Int.cast_injective (α := ℚ)
  rw [← projection_linear,hY,hp]

theorem lift_balanced {A : L → AffineMap I s} {d : L → I → ℤ}
    (h : Balanced A d) : Liftable A d := by
  obtain ⟨Y,c,hm,hc⟩ := h
  refine ⟨fun l => graphLinear I s (Y l),?_,fun l i => ?_⟩
  · have e := segment_zero c
    rwa [hc,graph_demand,neg_eq_zero] at e
  rw [projection_linear,hm]

theorem balance_iff (A : L → AffineMap I s) (d : L → I → ℤ) :
    Balanced A d ↔ Liftable A d := ⟨lift_balanced,realize_lift⟩

omit [DecidableEq I] in
theorem lifted_smul (A : L → AffineMap I s) (x : L → Exterior I s) (q : ℚ) :
    liftedBoundary A (q • x) = q • liftedBoundary A x := by
  simp only [liftedBoundary,Pi.smul_apply,map_smul,Finset.smul_sum,smul_sub]

theorem balance_saturated (A : L → AffineMap I s) (d : L → I → ℤ) (z : ℤ) (hz : z ≠ 0) :
    Balanced A (z • d) ↔ Balanced A d := by
  rw [balance_iff,balance_iff]
  constructor
  · rintro ⟨x,hx,hp⟩
    refine ⟨(z : ℚ)⁻¹ • x,by rw [lifted_smul,hx,smul_zero],?_⟩
    intro l i
    rw [Pi.smul_apply,map_smul,Pi.smul_apply,hp,Pi.smul_apply,Pi.smul_apply,
      zsmul_eq_mul,Int.cast_id,Int.cast_mul,smul_eq_mul,inv_mul_cancel_left₀]
    exact_mod_cast hz
  rintro ⟨x,hx,hp⟩
  refine ⟨(z : ℚ) • x,by rw [lifted_smul,hx,smul_zero],?_⟩
  intro l i
  rw [Pi.smul_apply,map_smul,Pi.smul_apply,hp,Pi.smul_apply,Pi.smul_apply,zsmul_eq_mul,Int.cast_id,
    Int.cast_mul,smul_eq_mul]

omit [Fintype I] in
theorem mass_short (e : Short I (Param s)) :
    mass I s (shortBoundary (basisVertex I (Param s)) e) = 0 := by
  cases e <;> simp only [shortBoundary,map_sub,map_add,mass_basis,sub_self]

omit [Fintype I] in
theorem mass_segments (c : Segments I s) : mass I s (segmentBoundary I s c) = 0 := by
  rw [segmentBoundary,Finsupp.linearCombination_apply,Finsupp.sum,map_sum]
  exact Finset.sum_eq_zero fun e _ => by rw [map_zsmul,mass_short,smul_zero]

theorem Balanced.cycle {A : L → AffineMap I s} {d : L → I → ℤ} (h : Balanced A d) (i : I) :
    ∑ l, ((∑ j, (A l).matrix i j * d l j) - d l i) = 0 := by
  obtain ⟨Y,c,hm,hc⟩ := h
  have he := congrFun (mass_segments c) i
  rw [hc,demand,map_sum,Finset.sum_apply] at he
  simp only [map_sub,Pi.sub_apply,AffineMap.mass_transport,hm,Pi.zero_apply] at he
  rw [← neg_eq_zero,← Finset.sum_neg_distrib]
  simpa only [neg_sub] using he

end Nilsson.Affine.Edge
