module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Nilsson.Graphs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-! Graph restriction on exterior squares. -/
@[expose] public section
noncomputable section
namespace Nilsson.Graph
open Module exteriorPower
abbrev F := ZMod 2
variable {R U H : Type*} [AddCommGroup R] [Module F R] [AddCommGroup U] [Module F U]
  [AddCommGroup H] [Module F H]

abbrev Sq (V : Type*) [AddCommGroup V] [Module F V] := ⋀[F]^2 V

def wedge (x y : R) : Sq R := ιMulti F 2 ![x,y]

lemma swap (x y : R) : wedge x y = - wedge y x := by
  have he : ![y,x] ∘ Equiv.swap (0 : Fin 2) 1 = ![x,y] := by
    funext j
    fin_cases j <;> simp
  rw [wedge, wedge, ← he]
  exact (ιMulti F 2).map_swap _ (by decide)

def alt (D : Sq R →ₗ[F] H) : R →ₗ[F] R →ₗ[F] H :=
  LinearMap.mk₂ F (fun a b => D (wedge a b))
    (by intro a b c; rw [wedge, (ιMulti F 2).map_vecCons_add, map_add]; rfl)
    (by intro t a b; rw [wedge, (ιMulti F 2).map_vecCons_smul, map_smul]; rfl)
    (by intro a b c; rw [swap, wedge, (ιMulti F 2).map_vecCons_add, neg_add, map_add,
        swap a b, swap a c]; rfl)
    (by intro t a b; rw [swap, wedge, (ιMulti F 2).map_vecCons_smul, ← smul_neg,
        map_smul, swap a b]; rfl)

theorem alt_diag (D : Sq R →ₗ[F] H) (a : R) : alt D a a = 0 := by
  change D (ιMulti F 2 ![a,a]) = 0
  rw [(ιMulti F 2).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide), map_zero]

theorem alt_swap (D : Sq R →ₗ[F] H) (a b : R) : alt D a b = - alt D b a := by
  change D (wedge a b) = - D (wedge b a)
  rw [swap, map_neg]

abbrev coeff (f : Fin 2 → Dual F R) := pairingDual F R 2 (ιMulti F 2 f)

theorem detects [Finite R] (w : Sq R) (hw : w ≠ 0) :
    ∃ f : Fin 2 → Dual F R, coeff f w = 1 := by
  let b := finBasis F R
  have hn : (b.exteriorPower 2).repr w ≠ 0 := fun h => hw ((b.exteriorPower 2).repr.injective (h.trans (map_zero _).symm))
  obtain ⟨s, hs⟩ := Finsupp.ne_iff.mp hn
  rw [basis_repr_apply, Finsupp.zero_apply] at hs
  refine ⟨b.coord ∘ (Set.powersetCard.ofFinEmbEquiv.symm s), ?_⟩
  exact (show ∀ z : F, z ≠ 0 → z = 1 by decide) _ hs

def graph (L : R →ₗ[F] U) : R →ₗ[F] R × U := LinearMap.id.prod L
abbrev up (R : Type*) [AddCommGroup R] [Module F R] (U : Type*) [AddCommGroup U] [Module F U] :=
  LinearMap.inr F R U

def move (f : Fin 2 → Dual F R) (z u : U) : R →ₗ[F] U :=
  (f 0).smulRight z + (f 1).smulRight u

lemma graph_move (L : R →ₗ[F] U) (f : Fin 2 → Dual F R) (z u : U) (a : R) :
    graph (L + move f z u) a = graph L a + f 0 a • up R U z + f 1 a • up R U u := by
  ext <;> simp [graph, move, up, add_assoc]

variable (D : Sq (R × U) →ₗ[F] H)

def vertical : U →ₗ[F] U →ₗ[F] H :=
  (alt D).compl₁₂ (up R U) (up R U)

def drift (L : R →ₗ[F] U) (a b : R) (p : Dual F R) : U →ₗ[F] H :=
  p a • ((alt D).flip (graph L b)).comp (up R U) +
  p b • ((alt D) (graph L a)).comp (up R U)

lemma pure (L : R →ₗ[F] U) (f : Fin 2 → Dual F R) (a b : R) (z u : U) :
    alt D (graph (L + move f z u) a) (graph (L + move f z u) b) =
      (f 0 a * f 1 b - f 1 a * f 0 b) • vertical D z u +
      drift D L a b (f 0) z + drift D L a b (f 1) u + alt D (graph L a) (graph L b) := by
  rw [graph_move, graph_move]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, alt_diag,
    smul_zero, drift, LinearMap.comp_apply, LinearMap.flip_apply, vertical,
    LinearMap.compl₁₂_apply, smul_add, smul_smul, sub_smul]
  rw [alt_swap D (up R U u) (up R U z), smul_neg,
    mul_comm (f 0 b) (f 1 a), mul_comm (f 1 b) (f 0 a)]
  abel

def lift (L : R →ₗ[F] U) : Sq R →ₗ[F] Sq (R × U) := exteriorPower.map 2 (graph L)

theorem expand (L : R →ₗ[F] U) (f : Fin 2 → Dual F R) (w : Sq R) :
    ∃ T S : U →ₗ[F] H, ∀ z u,
      D (lift (L + move f z u) w) =
        coeff f w • vertical D z u + T z + S u + D (lift L w) := by
  have hw : w ∈ Submodule.span F (Set.range (ιMulti F 2 (M := R))) := by
    rw [ιMulti_span]; trivial
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, rfl⟩ := hw
    refine ⟨drift D L (v 0) (v 1) (f 0), drift D L (v 0) (v 1) (f 1), ?_⟩
    intro z u
    have hg (M : R →ₗ[F] U) : D (lift M (ιMulti F 2 v)) =
        alt D (graph M (v 0)) (graph M (v 1)) := by
      rw [lift, map_apply_ιMulti, show graph M ∘ v = ![graph M (v 0), graph M (v 1)]
        by funext i; fin_cases i <;> rfl]
      rfl
    simp only [hg, coeff, pairingDual_ιMulti_ιMulti, Matrix.det_fin_two, Matrix.of_apply]
    exact pure D L f _ _ z u
  | zero =>
    exact ⟨0, 0, by intros; simp⟩
  | add w w' _ _ ih ih' =>
    obtain ⟨T, S, h⟩ := ih
    obtain ⟨T', S', h'⟩ := ih'
    refine ⟨T+T', S+S', fun z u => ?_⟩
    simp only [map_add, h, h', add_smul, LinearMap.add_apply]
    abel
  | smul a w _ ih =>
    obtain ⟨T, S, h⟩ := ih
    refine ⟨a • T, a • S, fun z u => ?_⟩
    simp only [map_smul, h, smul_add, LinearMap.smul_apply, smul_eq_mul, smul_smul]

variable [Finite R] [Finite U]

/-- The extension is tested on the entire exterior square of the graph. -/
theorem ambient_bound
    (hd : ∀ z u, LinearIndependent F ![z,u] → D (wedge (up R U z) (up R U u)) ≠ 0) :
    Nat.card {L : R →ₗ[F] U // ∃ w : Sq R, w ≠ 0 ∧ D (lift L w) = 0} *
      2 ^ finrank F U ≤ 3 * 2 ^ (finrank F R).choose 2 * Nat.card (R →ₗ[F] U) := by
  let : Finite (R →ₗ[F] U) := Finite.of_injective
    (fun f : R →ₗ[F] U => (f : R → U)) DFunLike.coe_injective
  let : Finite (Sq R) := Finite.of_injective _ (finBasis F (Sq R)).equivFun.injective
  let Ω := {w : Sq R // w ≠ 0}
  let test (w : Ω) (L : R →ₗ[F] U) := D (lift L w.val)
  have he : {L : R →ₗ[F] U // ∃ w : Sq R, w ≠ 0 ∧ D (lift L w) = 0} ≃
      {L : R →ₗ[F] U // ∃ w : Ω, test w L = 0} :=
    Equiv.subtypeEquivRight (fun _ =>
      ⟨fun ⟨w, hw, h⟩ => ⟨⟨w, hw⟩, h⟩, fun ⟨w, h⟩ => ⟨w, w.property, h⟩⟩)
  have hc : Nat.card F = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hu : Nat.card U = 2 ^ finrank F U := by
    rw [Module.natCard_eq_pow_finrank (K := F), hc]
  have hw : Nat.card (Sq R) = 2 ^ (finrank F R).choose 2 := by
    rw [Module.natCard_eq_pow_finrank (K := F), hc, exteriorPower.finrank_eq]
  rw [Nat.card_congr he, ← hu, ← hw]
  refine (graph_union (vertical D) hd test ?_).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.card_le_card_of_injective (fun w : Ω => w.val) Subtype.val_injective)))
  intro w
  obtain ⟨f, hf⟩ := detects w.val w.property
  refine ⟨move f, fun L => ?_⟩
  obtain ⟨T, S, h⟩ := expand D L f w.val
  refine ⟨T, S, test w L, fun z u => ?_⟩
  simpa only [hf, one_smul] using h z u

end Nilsson.Graph

namespace Nilsson.Graph
open Module
variable {R U H I : Type*} [AddCommGroup R] [Module F R] [AddCommGroup U] [Module F U]
  [AddCommGroup H] [Module F H]

/-- Sum of the exterior squares of Wᵢ⁰ ⊕ U inside the exterior square of R × U. -/
def domain (W : I → Submodule F R) (U : Type*) [AddCommGroup U] [Module F U] :
    Submodule F (Sq (R × U)) :=
  ⨆ i, LinearMap.range (exteriorPower.map 2 ((W i).subtype.prodMap (LinearMap.id (M := U))))

def graphSpace (W : I → Submodule F R) (L : R →ₗ[F] U) :
    Submodule F (Sq (R × U)) :=
  ⨆ i, LinearMap.range (exteriorPower.map 2 ((graph L).comp (W i).subtype))

theorem graph_le (W : I → Submodule F R) (L : R →ₗ[F] U) :
    graphSpace W L ≤ domain W U := by
  apply iSup_le
  intro i
  refine le_trans ?_ (le_iSup (fun j => LinearMap.range
    (exteriorPower.map 2 ((W j).subtype.prodMap (LinearMap.id (M := U))))) i)
  have he : (graph L).comp (W i).subtype =
      ((W i).subtype.prodMap (LinearMap.id (M := U))).comp (graph (L.comp (W i).subtype)) := rfl
  rw [he, exteriorPower.map_comp]
  exact LinearMap.range_comp_le_range _ _

theorem graph_in_range (W : I → Submodule F R) (L : R →ₗ[F] U) :
    graphSpace W L ≤ LinearMap.range (lift L) := by
  apply iSup_le
  intro i
  rw [exteriorPower.map_comp]
  exact LinearMap.range_comp_le_range _ _

theorem vertical_mem [Nonempty I] (W : I → Submodule F R) (z u : U) :
    wedge (up R U z) (up R U u) ∈ domain W U := by
  obtain ⟨i⟩ := ‹Nonempty I›
  apply (le_iSup (fun j => LinearMap.range (exteriorPower.map 2
    ((W j).subtype.prodMap (LinearMap.id (M := U))))) i)
  refine ⟨wedge (up (W i) U z) (up (W i) U u), ?_⟩
  rw [wedge, wedge, exteriorPower.map_apply_ιMulti]
  congr 1
  funext j
  fin_cases j <;> rfl

/-- The subspace of the domain on which injectivity is required. -/
def portion (W : I → Submodule F R) (L : R →ₗ[F] U) : Submodule F (domain W U) :=
  (graphSpace W L).comap (domain W U).subtype

/-- Lemma graphs, with Δ defined only on the sum of exterior squares.
Multiplying the probability estimate by the sample count and 2^h avoids division. -/
theorem graph_bound [Nonempty I] [Finite R] [Finite U] (W : I → Submodule F R)
    (Δ : domain W U →ₗ[F] H)
    (hd : ∀ z u, LinearIndependent F ![z,u] →
      Δ ⟨wedge (up R U z) (up R U u), vertical_mem W z u⟩ ≠ 0) :
    Nat.card {L : R →ₗ[F] U // ¬ Set.InjOn Δ (portion W L : Set (domain W U))} *
      2 ^ finrank F U ≤ 3 * 2 ^ (finrank F R).choose 2 * Nat.card (R →ₗ[F] U) := by
  let : Finite (R →ₗ[F] U) := Finite.of_injective
    (fun f : R →ₗ[F] U => (f : R → U)) DFunLike.coe_injective
  obtain ⟨D, he⟩ := Δ.exists_extend
  have he' (x : domain W U) : D x = Δ x := DFunLike.congr_fun he x
  have hD (z u : U) (hu : LinearIndependent F ![z,u]) :
      D (wedge (up R U z) (up R U u)) ≠ 0 := by
    exact (he' ⟨_,vertical_mem W z u⟩).trans_ne (hd z u hu)
  have imp (L : R →ₗ[F] U) (h : ¬ Set.InjOn Δ (portion W L : Set (domain W U))) :
      ∃ w : Sq R, w ≠ 0 ∧ D (lift L w) = 0 := by
    by_contra hn
    apply h
    intro x hx y hy hxy
    have hm : (x.val - y.val) ∈ graphSpace W L := (graphSpace W L).sub_mem hx hy
    obtain ⟨w, hw⟩ := graph_in_range W L hm
    have hz : D (lift L w) = 0 := by rw [hw, map_sub, he', he', hxy, sub_self]
    have hw0 : w = 0 := by_contra fun hw' => hn ⟨w, hw', hz⟩
    rw [hw0, map_zero] at hw
    exact Subtype.ext (sub_eq_zero.mp hw.symm)
  refine le_trans (Nat.mul_le_mul_right _ ?_) (ambient_bound D hD)
  exact Nat.card_le_card_of_injective (fun x => ⟨x.val, imp x.val x.property⟩)
    (fun _ _ h => Subtype.ext (Subtype.mk.inj h))

end Nilsson.Graph
