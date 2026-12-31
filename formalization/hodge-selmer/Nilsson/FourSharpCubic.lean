module

public import Nilsson.FourSharpInduced
public import Nilsson.FourSharpCofinal

/-!
# The independent cyclic cubic factors

On the permutation kernel the conjugated characters are products
of a common quadratic sign with independent cubic characters. These
data suffice to prove faithfulness and the normal closure test.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp.Lattice

open Module
open scoped Classical

variable {G K W D : Type*} [Group G] [Field K] [AddCommGroup W] [Module K W]

structure Cubic (A : Inducing G K D) where
  sign : G → Kˣ
  value : G → D → Kˣ
  group : ∀ g, A.π g = 1 → sign g ^ 2 = 1 ∧ ∀ i, value g i ^ 3 = 1
  separate : ∀ g, A.π g = 1 → sign g = 1 → (∀ i, value g i = 1) → g = 1
  restriction : ∀ g, A.π g = 1 → ∀ i,
    A.χ ((A.r i)⁻¹*(g*A.r i)) = sign g * value g i
  factor : ∀ i, ∃ g, A.π g = 1 ∧ sign g = 1 ∧ value g i ≠ 1 ∧ ∀ j, j ≠ i → value g j = 1
  c : G
  conjugation : A.π c = 1 ∧ sign c = -1 ∧ ∀ i, value c i = 1

namespace Cubic

variable {A : Inducing G K D} (C : Cubic A) (u : Basis D K W)

include C in
theorem kernel {g : G} (h : A.representation u g = 1) : g = 1 := by
  have he (i : D) : (A.χ (A.arrow g i) : K) • u (A.π g i) = u i := by
    rw [← A.action,h]
    rfl
  have hg : A.π g = 1 := by
    apply Equiv.ext
    intro i
    change A.π g i = i
    by_contra hn
    have hh := congrArg (u.coord i) (he i)
    simp [hn] at hh
  have hv (i : D) : C.sign g * C.value g i = 1 := by
    rw [← C.restriction g hg i]
    apply Units.ext
    have hh := congrArg (u.coord i) (he i)
    simpa [Inducing.arrow,hg] using hh
  have hs : C.sign g = 1 := by
    have hh := congrArg (fun z : Kˣ => z^3) (hv A.o)
    change (C.sign g * C.value g A.o)^3 = 1^3 at hh
    rw [mul_pow,(C.group g hg).2,mul_one,one_pow,pow_succ,(C.group g hg).1,one_mul] at hh
    exact hh
  exact C.separate g hg hs (fun i => by simpa [hs] using hv i)

include C in
theorem monomial [Fintype D] : Monomial (A.representation u) u := by
  refine ⟨?_,?_,A.transitive u⟩
  · intro g h e
    have hh : A.representation u (g*h⁻¹) = 1 := by rw [map_mul,map_inv,e,mul_inv_cancel]
    exact mul_inv_eq_one.mp (C.kernel u hh)
  intro i
  obtain ⟨g,hg,hs,hi,hj⟩ := C.factor i
  refine ⟨g,(C.value g i:K),fun he => hi (Units.ext he),?_,?_⟩
  · rw [A.stabilizer u hg,C.restriction g hg,hs,one_mul]
  intro j hn
  rw [A.stabilizer u hg,C.restriction g hg,hs,hj j hn,one_mul,Units.val_one,one_smul]

theorem odd (x : W) : A.representation u C.c x = -x := by
  obtain ⟨hg,hs,hv⟩ := C.conjugation
  have he : (A.representation u C.c).toLinearMap = -LinearMap.id := by
    apply u.ext
    intro i
    change A.representation u C.c (u i) = -u i
    rw [A.stabilizer u hg,C.restriction C.c hg,hs,hv,mul_one,Units.val_neg,Units.val_one,
      neg_smul,one_smul]
  exact congrArg (fun f : W →ₗ[K] W => f x) he

end Cubic
end Nilsson.FourSharp.Lattice

#print axioms Nilsson.FourSharp.Lattice.Cubic.kernel
#print axioms Nilsson.FourSharp.Lattice.Cubic.monomial
#print axioms Nilsson.FourSharp.Lattice.Cubic.odd
