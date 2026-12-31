module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.SetTheory.Cardinal.Finite

/-! Conditional linear families. All constructions through the equivalence of
kernels and surjectivity of the randomization hold over arbitrary fields. -/

@[expose] public section
open LinearMap Module
noncomputable section
namespace Nilsson

variable {k V A W : Type*} [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup A] [Module k A]
  [AddCommGroup W] [Module k W]

variable (p : V →ₗ[k] A) (T : V →ₗ[k] W)

/-- The forced image TK. -/
abbrev forced := (ker p).map T

/-- The fixed part modulo the forced image. -/
def base : (V ⧸ ker p) →ₗ[k] (W ⧸ forced p T) :=
  (ker p).liftQ ((forced p T).mkQ.comp T) (by
    intro x hx
    exact Submodule.Quotient.mk_eq_zero _ |>.mpr ⟨x, hx, rfl⟩)

def embed : (V ⧸ ker p) →ₗ[k] A := (ker p).liftQ p le_rfl

/-- Random part, as a linear operator between Hom spaces. -/
def noise : (A →ₗ[k] W) →ₗ[k] ((V ⧸ ker p) →ₗ[k] (W ⧸ forced p T)) where
  toFun U := (forced p T).mkQ.comp (U.comp (embed p))
  map_add' U U' := by ext x; simp
  map_smul' c U := by ext x; simp

def induced (U : A →ₗ[k] W) := base p T + noise p T U

@[simp] theorem induced_mk (U : A →ₗ[k] W) (x : V) :
    induced p T U ((ker p).mkQ x) = (forced p T).mkQ ((T + U.comp p) x) := by
  rw [LinearMap.add_apply, map_add]
  rfl

theorem noise_surjective : Function.Surjective (noise p T) := by
  obtain ⟨r, hr⟩ := (embed p).exists_leftInverse_of_injective
    ((ker p).ker_liftQ_eq_bot' p rfl)
  obtain ⟨s, hs⟩ := (forced p T).mkQ.exists_rightInverse_of_surjective
    (range_eq_top.mpr (forced p T).mkQ_surjective)
  intro f
  refine ⟨s.comp (f.comp r), ?_⟩
  change (forced p T).mkQ.comp ((s.comp (f.comp r)).comp (embed p)) = f
  rw [comp_assoc, comp_assoc, hr, comp_id, ← comp_assoc, hs, id_comp]

variable (U : A →ₗ[k] W)

/-- Restrict the projection to the kernel of the original map. -/
def kernelProjection : ker (T + U.comp p) →ₗ[k] ker (induced p T U) :=
  ((ker p).mkQ.comp (ker (T + U.comp p)).subtype).codRestrict _ (by
    intro x
    rw [mem_ker, comp_apply, induced_mk, Submodule.subtype_apply, mem_ker.mp x.property, map_zero])

theorem kernelProjection_surjective : Function.Surjective (kernelProjection p T U) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := (ker p).mkQ_surjective y
  rw [mem_ker, induced_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
  obtain ⟨z, hz, he⟩ := hy
  have hz' : (T + U.comp p) z = (T + U.comp p) x := by
    rw [LinearMap.add_apply, comp_apply, mem_ker.mp hz, map_zero, add_zero, he]
  refine ⟨⟨x - z, mem_ker.mpr (by rw [map_sub, hz', sub_self])⟩, Subtype.ext ?_⟩
  change (ker p).mkQ (x - z) = (ker p).mkQ x
  rw [map_sub, show (ker p).mkQ z = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hz, sub_zero]

/-- The only injectivity required is on the forced subspace. -/
def kernelEquiv (h : Set.InjOn T (ker p : Set V)) :
    ker (T + U.comp p) ≃ₗ[k] ker (induced p T U) :=
  LinearEquiv.ofBijective (kernelProjection p T U) ⟨by
    apply ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have hzero := congrArg Subtype.val (mem_ker.mp hx)
    have hxK : (x : V) ∈ ker p := (Submodule.Quotient.mk_eq_zero _).mp hzero
    have ht := mem_ker.mp x.property
    rw [LinearMap.add_apply, comp_apply, mem_ker.mp hxK, map_zero, add_zero] at ht
    exact Subtype.ext (h hxK (zero_mem _) (ht.trans (map_zero T).symm)),
    kernelProjection_surjective p T U⟩

@[simp] theorem kernelEquiv_apply (h : Set.InjOn T (ker p : Set V))
    (x : ker (T + U.comp p)) :
    (kernelEquiv p T U h x : V ⧸ ker p) = (ker p).mkQ x := rfl

/-- An affine surjection is a product projection up to a change of coordinates. -/
def affineSplit (L : V →ₗ[k] W) (hL : Function.Surjective L) (b : W) :
    V ≃ W × ker L where
  toFun x := ⟨b + L x, x - (hL (L x)).choose, by
    rw [mem_ker, map_sub, (hL (L x)).choose_spec, sub_self]⟩
  invFun y := y.2.val + (hL (y.1 - b)).choose
  left_inv x := by simp
  right_inv := by
    rintro ⟨y, z⟩
    have hz := mem_ker.mp z.property
    apply Prod.ext
    · simp [map_add, hz, (hL (y - b)).choose_spec]
    · apply Subtype.ext
      simp [map_add, hz, (hL (y - b)).choose_spec]

theorem affine_event_card (L : V →ₗ[k] W) (hL : Function.Surjective L) (b : W) (P : W → Prop) :
    Nat.card {x // P (b + L x)} = Nat.card {y // P y} * Nat.card (ker L) := by
  rw [← Nat.card_prod]
  exact Nat.card_congr (((affineSplit L hL b).subtypeEquiv
    (q := fun s => P s.1) (fun _ => Iff.rfl)).trans Equiv.prodSubtypeFstEquivSubtypeProd)

/-- Every event has the same multiplicity factor. -/
theorem induced_event_card (P : ((V ⧸ ker p) →ₗ[k] (W ⧸ forced p T)) → Prop) :
    Nat.card {u // P (induced p T u)} =
      Nat.card {f // P f} * Nat.card (ker (noise p T)) :=
  affine_event_card _ (noise_surjective p T) (base p T) P

theorem induced_fiber_card (f : (V ⧸ ker p) →ₗ[k] (W ⧸ forced p T)) :
    Nat.card {u // induced p T u = f} = Nat.card (ker (noise p T)) := by
  rw [induced_event_card p T (· = f)]
  simp

theorem all_card :
    Nat.card (A →ₗ[k] W) =
    Nat.card ((V ⧸ ker p) →ₗ[k] (W ⧸ forced p T)) * Nat.card (ker (noise p T)) :=
  (Nat.card_congr (affineSplit _ (noise_surjective p T) (base p T))).trans (Nat.card_prod _ _)

def forcedEquiv (h : Set.InjOn T (ker p : Set V)) : ker p ≃ₗ[k] forced p T :=
  LinearEquiv.ofBijective ((T.comp (ker p).subtype).codRestrict (forced p T)
    (fun x => ⟨x, x.property, rfl⟩)) ⟨fun x y e => Subtype.ext
      (h x.property y.property (congrArg Subtype.val e)), by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩⟩

section Rank
variable [FiniteDimensional k V] [FiniteDimensional k W]

omit [FiniteDimensional k W] in
theorem rank_formula (h : Set.InjOn T (ker p : Set V)) :
    finrank k (range (T + U.comp p)) =
      finrank k (range (induced p T U)) + finrank k (ker p) := by
  have he := (kernelEquiv p T U h).finrank_eq
  have ht := (T + U.comp p).finrank_range_add_finrank_ker
  have hi := (induced p T U).finrank_range_add_finrank_ker
  have hp := (ker p).finrank_quotient_add_finrank
  omega

theorem bad_iff (h : Set.InjOn T (ker p : Set V)) :
    finrank k (range (T + U.comp p)) < min (finrank k V) (finrank k W) ↔
      finrank k (range (induced p T U)) <
        min (finrank k (V ⧸ ker p)) (finrank k (W ⧸ forced p T)) := by
  rw [rank_formula p T U h]
  have he := (forcedEquiv p T h).finrank_eq
  have hp := (ker p).finrank_quotient_add_finrank
  have ht := (forced p T).finrank_quotient_add_finrank
  omega

end Rank
end Nilsson
