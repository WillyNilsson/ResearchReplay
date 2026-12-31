module

public import Nilsson.FourSharpCircle
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# The integral determinant lattice in signed embedding coordinates

I indexes one embedding from each conjugate pair. A list index j
records a pair (F,s) together with the embedding τ. The relation
same j σ σ' records an orbit under the stabilizer of τ.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp.Lattice

open Finset
open scoped Classical

abbrev X (I : Type*) := I → ℤ
abbrev Emb (I : Type*) := I × Bool
abbrev Counts (I : Type*) := Emb I → ℕ

variable {I J : Type*}

def bar (σ : Emb I) : Emb I := (σ.1,!σ.2)

def signed (m : X I) (σ : Emb I) := if σ.2 then -m σ.1 else m σ.1

def charge (a : Counts I) : X I := fun i => (a (i,false):ℤ) - a (i,true)

def positive (m : X I) : Counts I := fun σ => (signed m σ).toNat

def neutral (b : I → ℕ) : Counts I := fun σ => b σ.1

def basis (i : I) : X I := fun j => if i = j then 1 else 0

theorem charge_positive (m : X I) : charge (positive m) = m := by
  funext i
  simp [charge,positive,signed]
  omega

theorem signed_charge (a : Counts I) (σ : Emb I) :
    signed (charge a) σ = (a σ:ℤ) - a (bar σ) := by
  obtain ⟨i,b⟩ := σ
  cases b <;> simp [signed,bar,charge]

theorem charge_neutral (a : Counts I) (b : I → ℕ) :
    charge (a + neutral b) = charge a := by
  ext i
  simp only [charge,neutral,Pi.add_apply,Nat.cast_add]
  omega

theorem charge_add (a b : Counts I) : charge (a+b) = charge a + charge b := by
  ext i
  simp only [charge,Pi.add_apply,Nat.cast_add]
  omega

theorem canonical (a : Counts I) :
    ∃ b, a = positive (charge a) + neutral b := by
  refine ⟨fun i => min (a (i,false)) (a (i,true)),?_⟩
  funext ⟨i,t⟩
  cases t <;> simp [charge,positive,signed,neutral]
  omega

theorem collect (m n : X I) :
    ∃ b, positive m + positive n = positive (m+n) + neutral b := by
  simpa only [charge_add,charge_positive] using canonical (positive m + positive n)

variable [Fintype I]

def norm (m : X I) : ℕ := ∑ i, (m i).natAbs

def size (a : Counts I) : ℕ := ∑ σ, a σ

theorem norm_sum (m : X I) : ∑ σ, (signed m σ).natAbs = 2 * norm m := by
  rw [Fintype.sum_prod_type,norm,mul_sum]
  apply sum_congr rfl
  intro i _
  simp [signed,two_mul]

theorem size_positive (m : X I) : size (positive m) = norm m := by
  rw [size,Fintype.sum_prod_type,norm]
  apply sum_congr rfl
  intro i _
  simp [positive,signed]
  omega

theorem norm_charge (a : Counts I) : norm (charge a) ≤ size a := by
  obtain ⟨b,hb⟩ := canonical a
  rw [← size_positive]
  calc
    _ ≤ size (positive (charge a) + neutral b) := sum_le_sum (fun _ _ => Nat.le_add_right _ _)
    _ = _ := congrArg size hb.symm

theorem generate (S : AddSubgroup (X I)) (h : ∀ i, basis i ∈ S) : S = ⊤ := by
  apply eq_top_iff.mpr
  intro m _
  have he : m = ∑ i, m i • basis i := by
    funext j
    rw [Finset.sum_apply]
    simp [Pi.smul_apply,basis]
  rw [he]
  exact S.sum_mem (fun i _ => S.zsmul_mem (h i) _)

structure Data (I J : Type*) where
  d : ℕ
  rank : J → ℕ
  same : J → Emb I → Emb I → Prop
  conjugate : ∀ j σ τ, same j σ τ → same j (bar σ) (bar τ)

namespace Data

variable (A : Data I J)

def Allowed (j : J) (m : X I) : Prop :=
  (∀ σ τ, A.same j σ τ → signed m σ = signed m τ) ∧ A.d * norm m ≤ A.rank j

def Y := AddSubgroup.closure {m | ∃ j, A.Allowed j m}

theorem mem {j : J} {m : X I} (h : A.Allowed j m) : m ∈ A.Y :=
  AddSubgroup.subset_closure ⟨j,h⟩

theorem neg {j : J} {m : X I} (h : A.Allowed j m) : A.Allowed j (-m) := by
  have he (σ) : signed (-m) σ = - signed m σ := by unfold signed; split <;> simp
  exact ⟨fun σ τ e => by rw [he,he,h.1 σ τ e],by simpa [norm] using h.2⟩

theorem count {j : J} {a : Counts I}
    (h : ∀ σ τ, A.same j σ τ → a σ = a τ) (hs : A.d * size a ≤ A.rank j) :
    A.Allowed j (charge a) := by
  constructor
  · intro σ τ e
    rw [signed_charge,signed_charge,h σ τ e,h _ _ (A.conjugate j σ τ e)]
  exact (Nat.mul_le_mul_left _ (norm_charge a)).trans hs

end Data
end Nilsson.FourSharp.Lattice

#print axioms Nilsson.FourSharp.Lattice.collect
#print axioms Nilsson.FourSharp.Lattice.norm_sum
#print axioms Nilsson.FourSharp.Lattice.size_positive
#print axioms Nilsson.FourSharp.Lattice.generate
#print axioms Nilsson.FourSharp.Lattice.Data.count
