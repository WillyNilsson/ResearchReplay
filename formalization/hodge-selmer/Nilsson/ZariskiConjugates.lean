module

public import Nilsson.ZariskiPolynomials

/-! Operators whose conjugates have polynomial entries through a
second representation form a subalgebra. -/
@[expose] public section
noncomputable section
namespace Nilsson.MatrixClosure
open Module LinearMap

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

variable (R : GL K V → GL K W → Prop)

def Tested (f : End K V) : Prop :=
  ∀ x : V, ∀ l : Dual K V, (fun u : GL K V => l (u.conj f x)) ∈ factors R

theorem scalar_test (a : K) : Tested R (algebraMap K (End K V) a) := by
  intro x l
  have e (u : GL K V) : u.conj (algebraMap K (End K V) a) =
      algebraMap K (End K V) a := (u.conjAlgEquiv K).commutes a
  simp only [e]
  exact scalar R _

theorem add_test {f g : End K V} (hf : Tested R f) (hg : Tested R g) :
    Tested R (f + g) := by
  intro x l
  simp only [map_add,LinearMap.add_apply]
  exact add_mem (hf x l) (hg x l)

variable [FiniteDimensional K V]

theorem mul_test {f g : End K V} (hf : Tested R f) (hg : Tested R g) :
    Tested R (f * g) := by
  intro x l
  let b := Module.finBasis K V
  have he : (fun u : GL K V => l (u.conj (f * g) x)) =
      ∑ i, (fun u : GL K V => b.coord i (u.conj g x)) *
        (fun u : GL K V => l (u.conj f (b i))) := by
    funext u
    have e : u.conj (f * g) = u.conj f * u.conj g := map_mul (u.conjAlgEquiv K) _ _
    have h := congrArg (fun t => l (u.conj f t)) (b.sum_repr (u.conj g x))
    simp only [map_sum,map_smul,smul_eq_mul] at h
    rw [e,mul_apply_eq_comp,Finset.sum_apply]
    exact h.symm
  rw [he]
  apply Subalgebra.sum_mem
  intro i _
  exact mul_mem (hg _ _) (hf _ _)

def operators : Subalgebra K (End K V) where
  carrier := {f | Tested R f}
  algebraMap_mem' := scalar_test R
  add_mem' := add_test R
  mul_mem' := mul_test R

end Nilsson.MatrixClosure
