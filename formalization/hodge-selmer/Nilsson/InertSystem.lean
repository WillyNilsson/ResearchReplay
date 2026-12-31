module

public import Nilsson.InertCoordinates

/-! The two stacked blocks before solving the fixed equations.
No full-rank hypothesis on the fixed block is required. -/
@[expose] public section
noncomputable section
namespace Nilsson.Inert
open Module LinearMap

structure System (k I V B W : Type*) [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup B] [Module k B] [AddCommGroup W] [Module k W] where
  fixed : V →ₗ[k] B
  inert : V →ₗ[k] (Option I → k)
  terms : V →ₗ[k] W

namespace System
variable {k I V B W : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup B] [Module k B] [AddCommGroup W] [Module k W]
  (s : System k I V B W)

def coords : V →ₗ[k] Gauge k I := (diagonal k I).mkQ ∘ₗ s.inert

def p : ker s.fixed →ₗ[k] Gauge k I := s.coords ∘ₗ (ker s.fixed).subtype
def T : ker s.fixed →ₗ[k] W := s.terms ∘ₗ (ker s.fixed).subtype

/-- Only constant inert vectors in the simultaneous kernel matter. -/
def Rigid : Prop :=
  ∀ x, s.fixed x = 0 → (∀ i, s.inert x (some i) = s.inert x none) → s.terms x = 0 → x = 0

theorem mem_forced (x : ker s.fixed) :
    x ∈ ker s.p ↔ ∀ i, s.inert x (some i) = s.inert x none := by
  rw [mem_ker,← mem_diagonal]
  exact Submodule.Quotient.mk_eq_zero _

theorem rigid_iff : s.Rigid ↔ Set.InjOn s.T (ker s.p : Set (ker s.fixed)) := by
  constructor
  · intro h x hx y hy he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply h _ (mem_ker.mp ((ker s.fixed).sub_mem x.2 y.2))
    · exact (s.mem_forced (x-y)).mp ((ker s.p).sub_mem hx hy)
    exact mem_ker.mp (show x.val-y.val ∈ ker s.terms by
      rw [mem_ker,map_sub]; exact sub_eq_zero.mpr he)
  intro h x hf hi he
  let v : ker s.fixed := ⟨x,mem_ker.mpr hf⟩
  have e := h ((s.mem_forced v).mpr hi) (zero_mem _) (he.trans (map_zero s.T).symm)
  exact congrArg Subtype.val e

variable (u : Gauge k I →ₗ[k] W)

def stacked : V →ₗ[k] B × W := s.fixed.prod (s.terms + u.comp s.coords)

theorem stacked_apply (x : V) :
    s.stacked u x = (s.fixed x,s.terms x + u ((diagonal k I).mkQ (s.inert x))) := rfl

theorem first (x : ker (s.stacked u)) : x.val ∈ ker s.fixed :=
  mem_ker.mpr (congrArg Prod.fst (mem_ker.mp x.2))

def afterFixed : ker (s.stacked u) ≃ₗ[k] ker (s.T + u.comp s.p) where
  toFun x := ⟨⟨x.val,s.first u x⟩,mem_ker.mpr (congrArg Prod.snd (mem_ker.mp x.2))⟩
  invFun x := ⟨x.val.val,mem_ker.mpr (Prod.ext (mem_ker.mp x.val.2) (mem_ker.mp x.2))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def quotientKernel (h : s.Rigid) :
    ker (s.stacked u) ≃ₗ[k] ker (induced s.p s.T u) :=
  (s.afterFixed u).trans (kernelEquiv s.p s.T u (s.rigid_iff.mp h))

theorem quotientKernel_apply (h : s.Rigid) (x : ker (s.stacked u)) :
    (s.quotientKernel u h x : ker s.fixed ⧸ ker s.p) =
      (ker s.p).mkQ ⟨x.val,s.first u x⟩ := rfl

variable [FiniteDimensional k V]

theorem rank_stacked : finrank k (range (s.stacked u)) =
    finrank k (range s.fixed) + finrank k (range (s.T + u.comp s.p)) := by
  have h := (s.afterFixed u).finrank_eq
  have a := (s.stacked u).finrank_range_add_finrank_ker
  have b := s.fixed.finrank_range_add_finrank_ker
  have c := (s.T + u.comp s.p).finrank_range_add_finrank_ker
  omega

def capacity := min (finrank k V) (finrank k (range s.fixed) + finrank k W)

theorem full_iff : finrank k (range (s.stacked u)) = s.capacity ↔
    finrank k (range (s.T + u.comp s.p)) = min (finrank k (ker s.fixed)) (finrank k W) := by
  rw [s.rank_stacked,capacity]
  have h := s.fixed.finrank_range_add_finrank_ker
  omega

theorem bad_iff : finrank k (range (s.stacked u)) < s.capacity ↔
    finrank k (range (s.T + u.comp s.p)) < min (finrank k (ker s.fixed)) (finrank k W) := by
  rw [s.rank_stacked,capacity]
  have h := s.fixed.finrank_range_add_finrank_ker
  omega

end System
end Nilsson.Inert
