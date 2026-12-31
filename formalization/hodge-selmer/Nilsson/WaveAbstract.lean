module

public import Nilsson.WaveDescent

/-! The two-operator lemma (tropical-hodge/bridge.tex, lem:abstract).
No Hodge decomposition, Weyl operator or adjoint is an input. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wave
open Module LinearMap
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Compatibility with the *given* quotient map on both gradings and operators. -/
structure Induced (D : End ℝ V) (X : Axis V) (Z : Axis (Cohomology D)) : Prop where
  grades : ∀ k, Z.G k = ((X.G k).comap (ker D).subtype).map (cls D)
  action : ∀ x : ker D, ∀ hx : X.E x ∈ ker D, Z.E (cls D x) = cls D ⟨X.E x,hx⟩

variable [FiniteDimensional ℝ V] {X Y : Axis V} {ψ q : Pairing V} {D A : End ℝ V}

theorem Separates.perfect (hs : Separates ψ) : Function.Bijective ψ := by
  have inj : Function.Injective ψ := by
    intro x y he
    apply sub_eq_zero.mp
    apply hs
    intro z
    rw [map_sub,he,sub_self,LinearMap.zero_apply]
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp inj⟩

namespace HodgeData
variable (h : HodgeData q D A)
variable (fx : Fixed X (lap D A)) (fy : Fixed Y (lap D A))

def descend (ψ : Pairing V) : Pairing (Cohomology D) := (ψ ∘ₗ h.rep).compl₂ h.rep

theorem desc_classes (hd : ∀ x y, ψ (D x) y = -ψ x (D y)) (x y : ker D) :
    h.descend ψ (cls D x) (cls D y) = ψ x y := by
  obtain ⟨u,hu⟩ := h.proj_diff _ (mem_ker.mp x.2)
  obtain ⟨v,hv⟩ := h.proj_diff _ (mem_ker.mp y.2)
  have ex := hd u (h.project y)
  rw [h.proj_cyc,map_zero,neg_zero,hu,map_sub,LinearMap.sub_apply] at ex
  have ey := hd x v
  rw [mem_ker.mp x.2,map_zero,LinearMap.zero_apply,hv,map_sub] at ey
  exact (sub_eq_zero.mp ex).symm.trans (sub_eq_zero.mp (neg_eq_zero.mp ey.symm)).symm

include fx

theorem induced (hd : Step X D) : Induced D X (h.axis fx) :=
  ⟨h.grade_classes fx,fun x _ => h.action_classes fx hd x⟩

theorem compatible (hc : Compatible X ψ) : Compatible (h.axis fx) (h.descend ψ) where
  skew x y := by
    change ψ (h.rep (h.action X x)) (h.rep y) = -ψ (h.rep x) (h.rep (h.action X y))
    rw [h.intertwine fx,h.intertwine fx,hc.skew]
  orth a b ne x hx y hy := hc.orth a b ne (h.rep x) hx (h.rep y) hy

include fy

theorem on_prim (m n : ℕ) (x y : Cohomology D) :
    twist (h.axis fx) (h.axis fy) (h.descend ψ) m n x y =
      twist X Y ψ m n (h.rep x) (h.rep y) := by
  change ψ (h.rep x) (h.rep ((h.action X^m) ((h.action Y^n) y))) =
    ψ (h.rep x) ((X.E^m) ((Y.E^n) (h.rep y)))
  rw [h.powers fx,h.powers fy]

theorem polarized (hp : Polarized X Y ψ) :
    Polarized (h.axis fx) (h.axis fy) (h.descend ψ) := by
  intro m n
  constructor
  · intro x hx y hy
    rw [h.on_prim fx fy,h.on_prim fx fy]
    exact (hp m n).sym _ ⟨h.rep_prim fx hx.1,h.rep_prim fy hx.2⟩
      _ ⟨h.rep_prim fx hy.1,h.rep_prim fy hy.2⟩
  intro x hx ne
  rw [h.on_prim fx fy]
  exact (hp m n).pos _ ⟨h.rep_prim fx hx.1,h.rep_prim fy hx.2⟩
    (fun e => ne (h.rep_inj (e.trans (map_zero _).symm)))

theorem separates (R : Rotation X) (S : Rotation Y) (he : q = metric R S ψ) :
    Separates (h.descend ψ) := by
  intro c hc
  have hh : lap D A (R.w (S.w (h.rep c))) = 0 := by
    rw [R.natural _ fx.commute.symm fx.grade,S.natural _ fy.commute.symm fy.grade,
      h.rep_har,map_zero,map_zero]
  have hz := hc (h.send (R.w (S.w (h.rep c))))
  change ψ (h.rep c) (h.rep (h.send (R.w (S.w (h.rep c))))) = 0 at hz
  rw [h.rep_send,h.fixes hh] at hz
  apply h.rep_inj
  rw [map_zero]
  apply h.zero_norm
  exact (congrArg (fun form : Pairing V => form (h.rep c) (h.rep c)) he).trans hz

end HodgeData

/-- Two commuting real Lefschetz operators and their primitive polarizations
pass to cohomology. Each graded piece and the pairing are the ones induced
from cycles. The target pairing gives an isomorphism to the algebraic dual. -/
theorem two_lefschetz (a : Along X Y) (b : Along Y X)
    (hx : Compatible X ψ) (hy : Compatible Y ψ) (hs : Separates ψ)
    (hp : Polarized X Y ψ) (dx : Step X D) (dy : Step Y D) (sq : D*D = 0)
    (skew : ∀ x y, ψ (D x) y = -ψ x (D y)) :
    ∃ (Z W : Axis (Cohomology D)) (φ : Pairing (Cohomology D)),
      Induced D X Z ∧ Induced D Y W ∧
      (∀ x y : ker D, φ (cls D x) (cls D y) = ψ x y) ∧
      Along Z W ∧ Along W Z ∧ Compatible Z φ ∧ Compatible W φ ∧
      Separates φ ∧ Function.Bijective φ ∧ Polarized Z W φ := by
  obtain ⟨R⟩ := hx.rotation hs
  obtain ⟨S⟩ := hy.rotation hs
  have h : HodgeData (metric R S ψ) D (adj R S D) :=
    ⟨a.positive R S b hx hy hp, adjoint R S skew, sq⟩
  have fx : Fixed X (lap D (adj R S D)) :=
    ⟨a.lap_action R S dx dy sq,fun _ _ => Along.lap_grade R S b dx⟩
  have fy : Fixed Y (lap D (adj R S D)) := by
    rw [a.adj_swap R S b]
    exact ⟨b.lap_action S R dy dx sq,fun _ _ => Along.lap_grade S R a dy⟩
  have sep := h.separates fx fy R S (ψ := ψ) rfl
  exact ⟨h.axis fx,h.axis fy,h.descend ψ,h.induced fx dx,h.induced fy dy,h.desc_classes skew,
    h.together fx fy a,h.together fy fx b,h.compatible fx hx,h.compatible fy hy,
    sep,sep.perfect,h.polarized fx fy hp⟩

end Nilsson.Wave
