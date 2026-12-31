module

public import Nilsson.WaveCohomology

/-! Descent of a Lefschetz axis and of the row and column decompositions
using the actual quotient of cycles by boundaries. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wave
open Module LinearMap
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

structure Fixed (X : Axis V) (L : End ℝ V) : Prop where
  commute : Commute X.E L
  grade : ∀ k x, x ∈ X.G k → L x ∈ X.G k

variable {X Y : Axis V} {q : Pairing V} {D A : End ℝ V}

theorem Fixed.up {L : End ℝ V} (f : Fixed X L) {m : ℕ} {x : V}
    (hx : x ∈ X.G m) (hh : L ((X.E^m) x) = 0) : L x = 0 := by
  apply (X.hard m).injOn (f.grade _ _ hx) (zero_mem _)
  rw [← inter _ _ f.commute.symm,hh,map_zero]

namespace HodgeData
variable [FiniteDimensional ℝ V] (h : HodgeData q D A)
variable (fx : Fixed X (lap D A)) (fy : Fixed Y (lap D A))

def action (X : Axis V) : End ℝ (Cohomology D) := h.send ∘ₗ X.E ∘ₗ h.rep

include fx

theorem intertwine (x : Cohomology D) : h.rep (h.action X x) = X.E (h.rep x) := by
  change h.rep (h.send (X.E (h.rep x))) = _
  rw [h.rep_send,h.fixes]
  rw [← mul_apply_eq_comp,← fx.commute.eq,mul_apply_eq_comp,h.rep_har,map_zero]

theorem powers (m : ℕ) (x : Cohomology D) :
    h.rep ((h.action X ^ m) x) = (X.E^m) (h.rep x) := by
  induction m with
  | zero => simp
  | succ m ih => rw [step_pow,step_pow,h.intertwine fx,ih]

theorem graded (k : ℤ) :
    (X.G k).comap h.rep = (X.G k).map h.send := by
  ext c
  constructor
  · intro hc
    exact ⟨_,hc,h.send_rep c⟩
  rintro ⟨x,hx,rfl⟩
  change h.rep (h.send x) ∈ X.G k
  rw [h.rep_send]
  exact h.proj_mem _ (fx.grade k) hx

def axis (fx : Fixed X (lap D A)) : Axis (Cohomology D) where
  G k := (X.G k).comap h.rep
  E := h.action X
  lower k x hx := by
    change h.rep (h.action X x) ∈ X.G (k-2)
    rw [h.intertwine fx]
    exact X.lower k _ hx
  total := by
    simp_rw [h.graded fx]
    rw [← Submodule.map_iSup,X.total,Submodule.map_top,range_eq_top.mpr h.send_surj]
  bounded := by
    obtain ⟨N,hN⟩ := X.bounded
    refine ⟨N,fun n hn => ?_⟩
    rw [h.graded fx,hN _ hn,Submodule.map_bot]
  hard n := by
    constructor
    · intro x hx
      change h.rep ((h.action X ^ n) x) ∈ X.G (-(n:ℤ))
      rw [h.powers fx]
      exact (X.hard n).mapsTo hx
    · constructor
      · intro x hx y hy e
        apply h.rep_inj
        apply (X.hard n).injOn hx hy
        rw [← h.powers fx,← h.powers fx,e]
      intro x hx
      obtain ⟨y,hy,he⟩ := (X.hard n).surjOn (show h.rep x ∈ X.G (-(n:ℤ)) from hx)
      have hh := fx.up (m := n) hy (by rw [he,h.rep_har])
      have ey := (h.rep_send y).trans (h.fixes hh)
      refine ⟨h.send y,show h.rep (h.send y) ∈ X.G n by rwa [ey],h.rep_inj ?_⟩
      rw [h.powers fx,ey,he]

theorem rep_prim {m : ℕ} {x : Cohomology D} (hx : x ∈ (h.axis fx).prim m) :
    h.rep x ∈ X.prim m := by
  refine ⟨hx.1,mem_ker.mpr ?_⟩
  rw [← h.powers fx]
  exact (congrArg h.rep (mem_ker.mp hx.2)).trans (map_zero _)

theorem grade_classes (k : ℤ) :
    (h.axis fx).G k = ((X.G k).comap (ker D).subtype).map (cls D) := by
  ext c
  constructor
  · intro hc
    exact ⟨⟨h.rep c,h.rep_cyc c⟩,hc,(h.send_cyc _ _).symm.trans (h.send_rep c)⟩
  rintro ⟨x,hx,rfl⟩
  change h.rep (cls D x) ∈ X.G k
  rw [h.rep_cls]
  exact h.proj_mem _ (fx.grade k) hx

theorem action_classes (hd : Step X D) (x : ker D) :
    (h.axis fx).E (cls D x) =
      cls D ⟨X.E x,by
        change D (X.E x) = 0
        rw [← mul_apply_eq_comp,hd.comm.eq,mul_apply_eq_comp,mem_ker.mp x.2,map_zero]⟩ := by
  change h.send (X.E (h.rep (cls D x))) = _
  rw [h.rep_cls]
  have cyc : D (X.E (h.project x)) = 0 := by
    rw [← mul_apply_eq_comp,hd.comm.eq,mul_apply_eq_comp,h.proj_cyc,map_zero]
  rw [h.send_cyc _ cyc]
  symm
  obtain ⟨v,hv⟩ := h.proj_diff _ (mem_ker.mp x.2)
  apply cls_eq.mpr
  use X.E v
  change D (X.E v) = X.E x - X.E (h.project x)
  rw [← mul_apply_eq_comp,hd.comm.eq,mul_apply_eq_comp,hv,map_sub]

include fy

theorem together (a : Along X Y) : Along (h.axis fx) (h.axis fy) where
  commute := by
    apply LinearMap.ext
    intro x
    apply h.rep_inj
    change h.rep (h.action X (h.action Y x)) = h.rep (h.action Y (h.action X x))
    rw [h.intertwine fx,h.intertwine fy,h.intertwine fy,h.intertwine fx,
      ← mul_apply_eq_comp,a.commute.eq,mul_apply_eq_comp]
  stable b := by
    constructor
    · intro x hx
      change h.rep (h.action X x) ∈ Y.G b
      rw [h.intertwine fx]
      exact (a.stable b).down _ hx
    intro n x hx hk
    obtain ⟨z,hz,hk',e⟩ := (a.stable b).up n (h.rep x) hx hk
    have hh := fx.up hk' (by rw [e,h.rep_har])
    have ey := (h.rep_send z).trans (h.fixes hh)
    refine ⟨h.send z,show h.rep (h.send z) ∈ Y.G b by rwa [ey],
      show h.rep (h.send z) ∈ X.G n by rwa [ey],h.rep_inj ?_⟩
    exact (h.powers fx _ _).trans ((congrArg (⇑(X.E^n)) ey).trans e)
  split b := by
    apply le_antisymm (iSup_le fun _ => inf_le_right)
    intro c hc
    have hh : h.rep c ∈ ⨆ k, X.G k ⊓ Y.G b := by rw [a.split]; exact hc
    rw [← h.send_rep c]
    let U := ⨆ k, (h.axis fx).G k ⊓ (h.axis fy).G b
    refine Submodule.iSup_induction (motive := fun v => h.send v ∈ U) _ hh ?_
      (by simp) (fun u v hu hv => by rw [map_add]; exact add_mem hu hv)
    intro k z hz
    refine Submodule.mem_iSup_of_mem k ?_
    change h.rep (h.send z) ∈ X.G k ⊓ Y.G b
    rw [h.rep_send]
    exact ⟨h.proj_mem _ (fx.grade k) hz.1,h.proj_mem _ (fy.grade b) hz.2⟩

end HodgeData
end Nilsson.Wave
