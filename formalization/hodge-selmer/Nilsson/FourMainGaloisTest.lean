module

public import Nilsson.FourMainGalois
public import Nilsson.FourMainCompare

/-! # From conjugate-circle calculations to stabilizer tests -/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain

variable {k F K Ω J : Type*} [Field k] [Field F] [Field K] [Field Ω]
  [Algebra k F] [Algebra k K] [Algebra k Ω] [FiniteDimensional k F]
  [Algebra.IsSeparable k F] [IsAlgClosed Ω]

/-- Every transformation fixing the rational Hodge subspace fixes
an algebraic tensor passing all conjugate-circle tests. U is the
fixed subspace of the transformation in the chosen coordinates. -/
theorem galois_fixed (C : Submodule Ω (J → Ω)) (U : Submodule K (J → K))
    (h : ∀ y : J → k, (fun j => algebraMap k Ω (y j)) ∈ C →
      (fun j => algebraMap k K (y j)) ∈ U)
    (x : J → F) (conjugates : ∀ σ : F →ₐ[k] Ω, (fun j => σ (x j)) ∈ C)
    (τ : F →ₐ[k] K) : (fun j => τ (x j)) ∈ U := by
  let H : Submodule k (J → k) :=
    { carrier := {y | (fun j => algebraMap k K (y j)) ∈ U}
      zero_mem' := by simp; exact U.zero_mem
      add_mem' := by
        intro a b ha hb
        change (fun j => algebraMap k K ((a + b) j)) ∈ U
        simpa [Pi.add_def] using U.add_mem (show (fun j => algebraMap k K (a j)) ∈ U from ha)
          (show (fun j => algebraMap k K (b j)) ∈ U from hb)
      smul_mem' := by
        intro t a ha
        change (fun j => algebraMap k K ((t • a) j)) ∈ U
        simpa only [Pi.smul_def,smul_eq_mul,map_mul] using U.smul_mem (algebraMap k K t)
          (show (fun j => algebraMap k K (a j)) ∈ U from ha) }
  have hx := galois C H h x conjugates
  clear conjugates
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z,hz,rfl⟩ := hy
    simp only [AlgHom.commutes]
    exact hz
  | zero => simp; exact U.zero_mem
  | add y z _ _ hy hz =>
    simpa [Pi.add_def] using U.add_mem hy hz
  | smul a y _ hy =>
    simpa [Pi.smul_def] using U.smul_mem (τ a) hy

variable {G I : Type*} [Group G]

/-- The transformation tested on a balanced padded tensor yields
the indicated relation on its core and its CM factors. Only
rational Hodge tensors must be fixed in the input. -/
theorem CM.Test.of_galois {D : CM G K I} {m : ℕ} {b : I → ℤ}
    {R : G → Kˣ → Prop} (C : Submodule Ω (J → Ω)) (U : G → Submodule K (J → K))
    (h : ∀ g (y : J → k), (fun j => algebraMap k Ω (y j)) ∈ C →
      (fun j => algebraMap k K (y j)) ∈ U g)
    (x : (Fin m → Rows I) → J → F) (τ : F →ₐ[k] K)
    (weight : ∀ r, (∀ i, b i + ∑ j, sign (r j i) = 0) →
      ∀ σ : F →ₐ[k] Ω, (fun j => σ (x r j)) ∈ C)
    (action : ∀ r g, (fun j => τ (x r j)) ∈ U g → R g (∏ j, D.line g (r j))) :
    D.Test m b R := by
  intro r hr g
  exact action r g (galois_fixed C (U g) (h g) (x r) (weight r hr) τ)

end Nilsson.FourMain

#print axioms Nilsson.FourMain.galois_fixed
#print axioms Nilsson.FourMain.CM.Test.of_galois
