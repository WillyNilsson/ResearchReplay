module

public import Nilsson.KugaDense
public import Nilsson.ZariskiMap

/-! A group generated algebraically by a set of paired actions retains
the regular-module symmetries and normalizes the vector copy of T. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module LinearMap

variable {K T : Type*} [Field K] [CharZero K] [AddCommGroup T] [Module K T]
    [FiniteDimensional K T] (Q : QuadraticForm K T) (hn : Regular Q)

local notation "C" => CliffordAlgebra Q
local notation "Aut" => (C ≃ₗ[K] C)

variable (u v : CliffordAlgebra Q ≃ₗ[K] CliffordAlgebra Q)

variable (D : CliffordAlgebra Q ≃ₗ[K] Dual K (CliffordAlgebra Q))
open MatrixClosure
attribute [local instance] finite
variable (H : Subgroup (CliffordAlgebra Q ≃ₗ[K] CliffordAlgebra Q))
variable (U : Set (CliffordAlgebra Q ≃ₗ[K] CliffordAlgebra Q))

theorem symmetries (hu : Locus U u)
    (hy : ∀ a ∈ U, Compatible Q a D.toLinearMap) : Compatible Q u D.toLinearMap where
  right x y := MatrixClosure.commute U u hu (mulRight K y) (fun a h z => (hy a h).right z y) x
  parity := MatrixClosure.commute U u hu involute.toLinearMap (fun a h => (hy a h).parity)
  polar := pairing U u hu D.toLinearMap (fun a h => (hy a h).polar)

def retract : C →ₗ[K] T := (coord Q hn).comp (LinearMap.mul K C)

theorem retract_vector (t : T) : retract Q hn (ι Q t) = t := coord_left Q hn t

theorem projected (g : T ≃ₗ[K] T) (ha : Action Q u g) (t : T) :
    retract Q hn (u.conj (left Q t) 1) = g t := by
  rw [ha t,left_apply,mul_one,retract_vector]

include hn in
theorem projection_poly : poly K T ≤ factors (fun g a => Rel Q D a g) := by
  apply Algebra.adjoin_le
  rintro _ ⟨t,l,rfl⟩
  obtain ⟨p,hp,e⟩ := conjugate D (left Q t) 1 (l.comp (retract Q hn))
  refine ⟨p,hp,?_⟩
  intro g a r
  have he := e a r.1.polar
  rw [LinearMap.comp_apply,projected Q hn a g r.2] at he
  exact he

include hn in
theorem normal_closure (hu : Locus U u)
    (hy : ∀ a ∈ U, Compatible Q a D.toLinearMap)
    (hnorm : ∀ a ∈ U, ∃ g, Action Q a g) : Normal Q u := by
  intro t
  let X := left Q t
  refine ⟨retract Q hn (u.conj X 1),?_⟩
  ext y
  apply MatrixClosure.separate (K := K)
  intro l
  let k := l.comp ((mulRight K y).comp ((ι Q).comp (retract Q hn)))
  obtain ⟨p,hp,ep⟩ := conjugate D X 1 k
  obtain ⟨q,hq,eq⟩ := conjugate D X y l
  have e : p u = q u := by
    apply MatrixClosure.test U u hu hp hq
    intro a ha
    obtain ⟨g,hg⟩ := hnorm a ha
    rw [← ep a (hy a ha).polar,← eq a (hy a ha).polar]
    change l (left Q (retract Q hn (a.conj (left Q t) 1)) y) =
      l (a.conj (left Q t) y)
    rw [projected Q hn a g hg,hg]
  have h := (symmetries Q u D U hu hy).polar
  exact (ep u h).trans (e.trans (eq u h).symm)

end Nilsson.Kuga
