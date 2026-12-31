import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Averaging over a finite group (MumfordAveraging)

We formalize the purely algebraic averaging step used in the manuscript
("Averaging is exact"). Representations of a finite group `G` on `ℚ`-vector
spaces are monoid homomorphisms `G →* Module.End ℚ V`. The averaging
operator is the explicit finite sum `(1/|G|) • ∑ g, ρ g v`.

The geometric inputs, such as Leray, Lefschetz and the residue sequence,
are outside the scope of this file. Only the linear-algebra step is proved.
-/

namespace MumfordAveraging

variable {G : Type*} [Group G] [Fintype G]
variable {U V W : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W]

/-- `v` is fixed by the representation `ρ`. -/
def IsFixed (ρ : G →* Module.End ℚ V) (v : V) : Prop := ∀ g, ρ g v = v

/-- `f` intertwines the representations `ρ` and `σ`. -/
def Equivariant (ρ : G →* Module.End ℚ V) (σ : G →* Module.End ℚ W)
    (f : V →ₗ[ℚ] W) : Prop := ∀ g v, f (ρ g v) = σ g (f v)

/-- The averaging projector, given as an explicit finite sum. -/
noncomputable def avg (ρ : G →* Module.End ℚ V) (v : V) : V :=
  (Fintype.card G : ℚ)⁻¹ • ∑ g, ρ g v

theorem avg_fixed (ρ : G →* Module.End ℚ V) (v : V) : IsFixed ρ (avg ρ v) := by
  intro h
  unfold avg
  rw [map_smul, map_sum]
  congr 1
  calc ∑ g, ρ h (ρ g v) = ∑ g, ρ (h * g) v := by
        refine Finset.sum_congr rfl ?_
        intro g _
        rw [map_mul]
        rfl
    _ = ∑ g, ρ g v := Equiv.sum_comp (Equiv.mulLeft h) (fun g => ρ g v)

theorem avg_of_fixed (ρ : G →* Module.End ℚ V) (v : V) (hv : IsFixed ρ v) :
    avg ρ v = v := by
  unfold avg
  have hs : ∑ g, ρ g v = ∑ _g : G, v := Finset.sum_congr rfl (fun g _ => hv g)
  have hc : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hs, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

theorem avg_idem (ρ : G →* Module.End ℚ V) (v : V) : avg ρ (avg ρ v) = avg ρ v :=
  avg_of_fixed ρ _ (avg_fixed ρ v)

theorem avg_equivariant (ρ : G →* Module.End ℚ V) (σ : G →* Module.End ℚ W)
    (f : V →ₗ[ℚ] W) (hf : Equivariant ρ σ f) (v : V) :
    f (avg ρ v) = avg σ (f v) := by
  unfold avg
  rw [map_smul, map_sum]
  congr 1
  exact Finset.sum_congr rfl (fun g _ => hf g v)

/-- Scope: if an equivariant map is surjective on the ambient spaces, then it
is surjective on fixed points. -/
theorem surjective_on_fixed (ρ : G →* Module.End ℚ V) (σ : G →* Module.End ℚ W)
    (f : V →ₗ[ℚ] W) (hf : Equivariant ρ σ f) (hsurj : Function.Surjective f)
    (w : W) (hw : IsFixed σ w) : ∃ v, IsFixed ρ v ∧ f v = w := by
  obtain ⟨v0, hv0⟩ := hsurj w
  exact ⟨avg ρ v0, avg_fixed ρ v0, by rw [avg_equivariant ρ σ f hf, hv0, avg_of_fixed σ w hw]⟩

/-- Scope: a fixed vector in the image of an equivariant map has a fixed preimage. -/
theorem fixed_preimage (ρ : G →* Module.End ℚ V) (σ : G →* Module.End ℚ W)
    (f : V →ₗ[ℚ] W) (hf : Equivariant ρ σ f)
    (w : W) (hw : IsFixed σ w) (hr : w ∈ LinearMap.range f) :
    ∃ v, IsFixed ρ v ∧ f v = w := by
  obtain ⟨v0, hv0⟩ := LinearMap.mem_range.mp hr
  exact ⟨avg ρ v0, avg_fixed ρ v0, by rw [avg_equivariant ρ σ f hf, hv0, avg_of_fixed σ w hw]⟩

/-- Scope: in an equivariant sequence `U → V → W` that is exact at `V`, if
there are no invariants on `U` and none on `W`, then there are none on `V`. -/
theorem no_invariants_middle (ρU : G →* Module.End ℚ U) (ρV : G →* Module.End ℚ V)
    (ρW : G →* Module.End ℚ W) (f : U →ₗ[ℚ] V) (k : V →ₗ[ℚ] W)
    (hf : Equivariant ρU ρV f) (hk : Equivariant ρV ρW k)
    (hexact : LinearMap.ker k ≤ LinearMap.range f)
    (hU : ∀ u, IsFixed ρU u → u = 0) (hW : ∀ w, IsFixed ρW w → w = 0) :
    ∀ v, IsFixed ρV v → v = 0 := by
  intro v hv
  have hkv : IsFixed ρW (k v) := by
    intro g
    rw [← hk g v, hv g]
  have h0 : k v = 0 := hW _ hkv
  have hmem : v ∈ LinearMap.range f := hexact (LinearMap.mem_ker.mpr h0)
  obtain ⟨u, hu, hfu⟩ := fixed_preimage ρU ρV f hf v hv hmem
  rw [← hfu, hU u hu, map_zero]

end MumfordAveraging

#print axioms MumfordAveraging.avg_fixed
#print axioms MumfordAveraging.avg_of_fixed
#print axioms MumfordAveraging.avg_equivariant
#print axioms MumfordAveraging.surjective_on_fixed
#print axioms MumfordAveraging.fixed_preimage
#print axioms MumfordAveraging.no_invariants_middle
