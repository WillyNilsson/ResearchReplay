module

public import Nilsson.FourSharpLattice
public import Mathlib.Algebra.Module.Basic

/-!
# Necessity of integral equality using tensor coordinates

Instead of choosing a complex character of the quotient lattice,
we track support in the subgroup dY. This detects finite index too.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp.Lattice.Data

open Finset

variable {K I J V : Type*} [Field K] [Fintype I] (A : Data I J)

def scaled : AddSubgroup (X I) where
  carrier := {x | ∃ m ∈ A.Y, A.d • m = x}
  zero_mem' := ⟨0,A.Y.zero_mem,smul_zero _⟩
  add_mem' := by
    rintro _ _ ⟨m,hm,rfl⟩ ⟨n,hn,rfl⟩
    exact ⟨m+n,A.Y.add_mem hm hn,smul_add _ _ _⟩
  neg_mem' := by
    rintro _ ⟨m,hm,rfl⟩
    exact ⟨-m,A.Y.neg_mem hm,smul_neg _ _⟩

theorem scaled_iff (hd : 0 < A.d) (m : X I) :
    A.d • m ∈ A.scaled ↔ m ∈ A.Y := by
  constructor
  · rintro ⟨n,hn,he⟩
    have e : n = m := by
      ext i
      have hh := congrFun he i
      simp only [Pi.smul_apply,nsmul_eq_mul] at hh
      exact mul_left_cancel₀ (by omega : (A.d:ℤ) ≠ 0) hh
    exact e ▸ hn
  exact fun h => ⟨m,h,rfl⟩

def Inputs (K : Type*) [Field K] (w : V → X I) (r : ℕ)
    (U : Type) [Fintype U] (T : Tensor K V U) : Prop :=
  ∀ x, T x ≠ 0 →
    (Fintype.card U ≤ r ∧ ∀ i, (A.d:ℤ) ∣ weight w x i) ∨
    (∃ (j : J) (a : Counts I), (∀ σ τ, A.same j σ τ → a σ = a τ) ∧
      A.d * size a ≤ A.rank j ∧ weight w x = A.d • charge a)

omit [Fintype I] in
theorem short {U : Type} [Fintype U] {w : V → X I} (slot : ∀ t i, |w t i| ≤ 1)
    {x : U → V} (small : Fintype.card U < A.d)
    (center : ∀ i, (A.d:ℤ) ∣ weight w x i) : weight w x = 0 := by
  funext i
  have he : |weight w x i| ≤ Fintype.card U := by
    rw [weight,Finset.sum_apply]
    apply le_trans (abs_sum_le_sum_abs _ _)
    simpa using sum_le_sum (s:=univ) (fun u (_ : u ∈ univ) => slot (x u) i)
  by_contra hn
  obtain ⟨c,hc⟩ := center i
  have hne : c ≠ 0 := by
    intro h
    rw [hc,h,mul_zero] at hn
    exact hn rfl
  have hb : 1 ≤ |c| := abs_pos.mpr hne
  rw [hc,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)] at he
  have hh := (le_mul_of_one_le_right (Int.natCast_nonneg A.d) hb).trans he
  omega

variable {A} [Fintype V] {w : V → X I} {P D : V → V → K} {r : ℕ}

theorem obstruction (hr : r < A.d) (slot : ∀ t i, |w t i| ≤ 1)
    (hp : Neutral w P) (hd : Neutral w D)
    {U : Type} [Fintype U] {T : Tensor K V U}
    (h : Generated (A.Inputs K w r) P D T) : Supported w A.scaled T := by
  apply h.support hp hd
  intro Z _ B hB x hx
  rcases hB x hx with ⟨hs,hc⟩|⟨j,a,hfix,hs,he⟩
  · rw [A.short slot (hs.trans_lt hr) hc]
    exact A.scaled.zero_mem
  rw [he,A.scaled_iff (by omega)]
  exact A.mem (A.count hfix hs)

theorem necessary (hr : r < A.d) (slot : ∀ t i, |w t i| ≤ 1)
    (hp : Neutral w P) (hd : Neutral w D)
    (covers : ∀ i, ∃ (U : Type) (_ : Fintype U) (T : Tensor K V U) (x : U → V),
      Generated (A.Inputs K w r) P D T ∧ T x ≠ 0 ∧ weight w x = A.d • basis i) :
    A.Y = ⊤ := by
  apply generate
  intro i
  obtain ⟨U,hu,T,x,h,hx,he⟩ := covers i
  have hs := obstruction hr slot hp hd h x hx
  rwa [he,A.scaled_iff (by omega)] at hs

end Nilsson.FourSharp.Lattice.Data

#print axioms Nilsson.FourSharp.Lattice.Data.scaled_iff
#print axioms Nilsson.FourSharp.Lattice.Data.short
#print axioms Nilsson.FourSharp.Lattice.Data.obstruction
#print axioms Nilsson.FourSharp.Lattice.Data.necessary
