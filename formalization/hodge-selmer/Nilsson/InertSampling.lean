module

public import Nilsson.InertCoordinates

/-! A uniform solution to a constrained system yields a uniform map
on the all-ones quotient. No independence of the raw variables is needed. -/
@[expose] public section
noncomputable section
namespace Nilsson.Inert
open Module LinearMap Matrix

section Fibers
variable {Ω B : Type*}

def splitEvent (f : Ω → B) (P : B → Prop) :
    {x : Ω // P (f x)} ≃ Σ b : {b : B // P b}, {x : Ω // f x = b.val} where
  toFun x := ⟨⟨f x.val,x.2⟩,x.val,rfl⟩
  invFun x := ⟨x.2.val,by rw [x.2.prop]; exact x.1.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨b,hb⟩,x,hx⟩
    change f x = b at hx
    subst b
    rfl

theorem fiber_event [Finite Ω] [Finite B] (f : Ω → B) (c : ℕ)
    (h : ∀ b, Nat.card {x : Ω // f x = b} = c) (P : B → Prop) :
    Nat.card {x : Ω // P (f x)} = Nat.card {b : B // P b} * c := by
  let := Fintype.ofFinite B
  classical
  rw [Nat.card_congr (splitEvent f P), Nat.card_sigma]
  simp only [h,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

theorem fiber_all [Finite Ω] [Finite B] (f : Ω → B) (c : ℕ)
    (h : ∀ b, Nat.card {x : Ω // f x = b} = c) :
    Nat.card Ω = Nat.card B * c := by
  let := Fintype.ofFinite B
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f),Nat.card_sigma]
  simp only [h,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

end Fibers

variable {k ι κ I ρ W : Type*} [Field k] [Fintype ι] [Fintype κ] [DecidableEq κ]
  [Fintype I] [DecidableEq I] [AddCommGroup W] [Module k W]
  (M : Matrix ι κ k) (b : ι → k) (D : Finset κ)
  (e : ρ × I ≃ D) (w : (ρ → k) ≃ₗ[k] W)

abbrev Solutions := {x : κ → k // M *ᵥ x = b}

def rawMap (x : Solutions M b) : Gauge k I →ₗ[k] W :=
  readout k e w (fun j => x.val j.val)

omit [Fintype ι] [DecidableEq κ] in
theorem rawMap_apply (x : Solutions M b) (v : Option I → k) :
    rawMap M b D e w x ((diagonal k I).mkQ v) =
      w (fun r => ∑ i, x.val (e (r,i)).val * (v (some i) - v none)) :=
  readout_apply _ _ _ _ _

def SupportBound : Prop := ∀ c : ι → k, c ≠ 0 → D.card < (Function.support (c ᵥ* M)).ncard

variable [Finite k]

theorem raw_fiber (h : SupportBound M D) (u : Gauge k I →ₗ[k] W) :
    Nat.card {x : Solutions M b // rawMap M b D e w x = u} =
      Nat.card k ^ (Fintype.card κ - (Fintype.card ι + D.card)) := by
  rw [← count_with_prescribed M D h b ((readout k e w).symm u)]
  apply Nat.card_congr
  refine (Equiv.subtypeSubtypeEquivSubtypeInter (fun x => M *ᵥ x = b)
    (fun x => readout k e w (fun j => x j.val) = u)).trans
    (Equiv.subtypeEquivRight fun x => ?_)
  rw [← Equiv.eq_symm_apply]
  exact and_congr_right (fun _ => funext_iff)

variable [Finite W]

theorem raw_event (h : SupportBound M D) (P : (Gauge k I →ₗ[k] W) → Prop) :
    Nat.card {x : Solutions M b // P (rawMap M b D e w x)} =
      Nat.card {u : Gauge k I →ₗ[k] W // P u} *
        Nat.card k ^ (Fintype.card κ - (Fintype.card ι + D.card)) := by
  let : Finite (Gauge k I →ₗ[k] W) :=
    Finite.of_injective (fun f : Gauge k I →ₗ[k] W => ⇑f) DFunLike.coe_injective
  exact fiber_event _ _ (raw_fiber M b D e w h) P

include e w in
theorem raw_total [Fintype ρ] (h : SupportBound M D) :
    Nat.card (Solutions M b) = Nat.card k ^ (Fintype.card I * Fintype.card ρ) *
      Nat.card k ^ (Fintype.card κ - (Fintype.card ι + D.card)) := by
  let : Finite (Gauge k I →ₗ[k] W) :=
    Finite.of_injective (fun f : Gauge k I →ₗ[k] W => ⇑f) DFunLike.coe_injective
  rw [fiber_all _ _ (raw_fiber M b D e w h),uniform_map_count,gauge_dim,← w.finrank_eq,
    Module.finrank_pi]

end Nilsson.Inert
