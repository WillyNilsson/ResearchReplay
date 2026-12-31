module

public import Nilsson.WaveSplitting

/-! The perturbation and restriction step at one subdivision. The
first parameter where the splitting is used need not be strictly convex. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wave
open Module LinearMap

section Algebra
variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {X : Axis V} {ψ : Pairing V} {P : Panel X ψ}
variable {X' : Axis W} {ψ' : Pairing W} {Q : Panel X' ψ'}

def Panel.side (P : Panel X ψ) (n : ℕ) := P.G n ⊓ ker (P.L^(n+1))

def Panel.q (P : Panel X ψ) (m n : ℕ) : Pairing V := ψ.compl₂ (X.E^m * P.L^n)

def Panel.HR (P : Panel X ψ) := ∀ m n, Positive (P.q m n) (X.prim m ⊓ P.side n)

theorem Panel.hr_iff (Y : Axis V) (hg : Y.G = P.G) (he : Y.E = P.L) :
    P.HR ↔ Polarized X Y ψ := by
  unfold Panel.HR Panel.q Panel.side Polarized twist Axis.prim
  rw [hg,he]

theorem Panel.result [FiniteDimensional ℝ V] (hx : Compatible X ψ)
    (hs : Separates ψ) (hp : P.PrimInjective) (hr : P.HR) :
    ∃ Y : Axis V, Y.G = P.G ∧ Y.E = P.L ∧ Compatible Y ψ ∧
      Along X Y ∧ Along Y X ∧ Polarized X Y ψ := by
  obtain ⟨Y,hg,he,hy,a,b⟩ := P.complete hx hs hp
  exact ⟨Y,hg,he,hy,a,b,(Panel.hr_iff Y hg he).mp hr⟩

namespace Inclusion
variable (j : Inclusion P Q)
include j

theorem primitive (m n : ℕ) {x : V} (hx : x ∈ X.prim m ⊓ P.side n) :
    j.f x ∈ X'.prim m ⊓ Q.side n := by
  refine ⟨⟨j.first _ _ hx.1.1,mem_ker.mpr ?_⟩,j.second _ _ hx.2.1,mem_ker.mpr ?_⟩
  · rw [← power_intertwines _ _ _ j.wave,mem_ker.mp hx.1.2,map_zero]
  · rw [← power_intertwines _ _ _ j.cup,mem_ker.mp hx.2.2,map_zero]

theorem twisted (m n : ℕ) (x y : V) :
    Q.q m n (j.f x) (j.f y) = P.q m n x y := by
  change ψ' (j.f x) ((X'.E^m) ((Q.L^n) (j.f y))) = ψ x ((X.E^m) ((P.L^n) y))
  rw [← power_intertwines _ _ _ j.cup,← power_intertwines _ _ _ j.wave,j.pair]

theorem restrict (hr : Q.HR) : P.HR := by
  intro m n
  constructor
  · intro x hx y hy
    rw [← j.twisted,← j.twisted]
    exact (hr m n).sym _ (j.primitive m n hx) _ (j.primitive m n hy)
  intro x hx ne
  rw [← j.twisted]
  exact (hr m n).pos _ (j.primitive m n hx) (fun e => ne (j.inj (e.trans (map_zero _).symm)))

end Inclusion
end Algebra

section Topology
variable {T W : Type*} [TopologicalSpace T] [PreconnectedSpace T]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {X' : Axis W} {ψ' : Pairing W}
variable (Q : T → Panel X' ψ')

/-- Preconnectedness is enough, so this applies on a convex cone of classes
as well as on a short interval including one pullback endpoint. -/
theorem panel_propagate (hx : Compatible X' ψ') (hs : Separates ψ')
    (fixed : ∀ t u, (Q t).G = (Q u).G)
    (cont : Continuous (fun p : T × W => (Q p.1).L p.2))
    (inj : ∀ t, (Q t).PrimInjective) (s : T) (good : (Q s).HR) :
    ∀ t, (Q t).HR := by
  choose Y hg he hy a b using fun t => (Q t).complete hx hs (inj t)
  let c : Cone T X' ψ' := {
    Y := Y
    G := (Q s).G
    fixed := fun t => (hg t).trans (fixed t s)
    across := a
    along := b
    compatible := hy
    vary := by simp_rw [he]; exact cont }
  intro t
  exact (Panel.hr_iff _ (hg t) (he t)).mpr (c.propagate hx hs s
    ((Panel.hr_iff _ (hg s) (he s)).mp good) t)

variable {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [FiniteDimensional ℝ V] {X : Axis V} {ψ : Pairing V} {P : Panel X ψ}

/-- One step down a sequence of subdivisions. The hard Lefschetz map
for the pullback is proved using the split exceptional summand, and
positivity at the pullback parameter then follows by deformation. -/
theorem descend_subdivision (hx : Compatible X ψ) (hs : Separates ψ)
    (hx' : Compatible X' ψ') (hs' : Separates ψ')
    (fixed : ∀ t u, (Q t).G = (Q u).G)
    (cont : Continuous (fun p : T × W => (Q p.1).L p.2))
    (hp : P.PrimInjective) (z : T) (j : Inclusion P (Q z))
    (Z : Axis U) (sp : Splitting j Z)
    (away : ∀ t, t ≠ z → (Q t).PrimInjective) (s : T) (good : (Q s).HR) :
    ∃ Y : Axis V, Y.G = P.G ∧ Y.E = P.L ∧ Compatible Y ψ ∧
      Along X Y ∧ Along Y X ∧ Polarized X Y ψ := by
  have inj (t : T) : (Q t).PrimInjective := by
    by_cases e : t = z
    · subst t
      exact sp.at_zero hx hs hp
    exact away t e
  have hz := panel_propagate Q hx' hs' fixed cont inj s good z
  exact Panel.result hx hs hp (j.restrict hz)

end Topology
end Nilsson.Wave
