module

public import Nilsson.EffectiveCriterion
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Common lengths, Tate shifts, and the minimum over simple constituents

Conjugations permute the allowed CM characters. A single tensor-closed
supply of sources gives the same degree for the whole orbit. The
parity needed in the converse is computed by evaluating the character
at −1, encoded additively in ZMod 2.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Effective

variable {Γ : Type*} [AddCommGroup Γ] {Ω : Set Γ}

def Sources.invariant (D : Sources Ω) : Sources Ω where
  has c n := ∀ e : Γ ≃+ Γ, (∀ a, e a ∈ Ω ↔ a ∈ Ω) → D.has (e c) n
  unit := fun e _ => by rw [map_zero]; exact D.unit
  letter := fun c h e he => D.letter _ ((he c).mpr h)
  tate := fun e _ => by rw [map_zero]; exact D.tate
  tensor := by
    intro c d i j h g e he
    rw [map_add]
    exact D.tensor _ _ _ _ (h e he) (g e he)

theorem charge_parity (τ : Γ →+ ZMod 2) (odd : ∀ c ∈ Ω, τ c = 1)
    (w : ℤ) (γ : Γ) (h : τ γ = (w : ZMod 2))
    (l : List Γ) (hl : Writes Ω γ l) : ∃ j : ℤ, w = (l.length : ℤ)+2*j := by
  have he (u : List Γ) (hu : ∀ c ∈ u, c ∈ Ω) : τ u.sum = (u.length : ZMod 2) := by
    induction u with
    | nil => simp
    | cons c u ih =>
      rw [List.sum_cons,map_add,odd _ (hu _ (List.mem_cons_self ..)),
        ih (fun a ha => hu a (List.mem_cons_of_mem _ ha)), List.length_cons,
        Nat.cast_succ,add_comm]
  have hc : ((w - l.length : ℤ) : ZMod 2) = 0 := by
    rw [Int.cast_sub,Int.cast_natCast,← h,← hl.2,he _ hl.1,sub_self]
  obtain ⟨j,hj⟩ := ZMod.intCast_eq_zero_iff_even.mp hc
  exact ⟨j,by omega⟩

/-- Scalar-extension and descent inputs for one simple constituent.
The action families are the derived actions on the given type and on
the tensor powers. The extracted map in degree a need only detect the
chosen representative in the orbit. Assembly takes the full orbit. -/
structure Constituent (Ω : Set Γ) where
  K : Type
  E : Type
  S : Type
  V : ℕ → Type
  [field : Field K]
  [group : AddCommGroup E]
  [mod : Module K E]
  [groups : ∀ n, AddCommGroup (V n)]
  [mods : ∀ n, Module K (V n)]
  ρ : S → E →ₗ[K] E
  σ : ∀ n, S → V n →ₗ[K] V n
  d : ℕ
  minimal : Minimal ρ σ d
  w : ℤ
  γ : Γ
  orbit : Set Γ
  conjugates : ∀ c ∈ orbit, ∃ e : Γ ≃+ Γ, (∀ a, e a ∈ Ω ↔ a ∈ Ω) ∧ e γ = c
  member : γ ∈ orbit
  τ : Γ →+ ZMod 2
  odd : ∀ c ∈ Ω, τ c = 1
  weight : τ γ = ((w-d : ℤ) : ZMod 2)
  occurs : ℤ → Prop
  sources : Sources Ω
  ambient : ∃ a, Nonempty (Detected Ω ρ σ d a γ)
  restrict : ∀ r, occurs r → ∃ a : ℕ, (a : ℤ) ≤ w-2*r ∧ Nonempty (Detected Ω ρ σ d a γ)
  evaluate : ∀ r, (∀ c ∈ orbit, sources.has c (w-2*r-d)) → occurs r

namespace Constituent

attribute [local instance] Constituent.field Constituent.group Constituent.mod
  Constituent.groups Constituent.mods

variable (U : Constituent Ω)

theorem common (c : Γ) (hc : c ∈ U.orbit) :
    (∃ l, Writes Ω c l) ∧ length Ω c = length Ω U.γ := by
  obtain ⟨a,⟨B⟩⟩ := U.ambient
  have h := (of_span U.minimal B.π B.active B.span B.diagrams).1
  obtain ⟨e,he,rfl⟩ := U.conjugates c hc
  refine ⟨?_,conjugate Ω e he _ h⟩
  obtain ⟨l,hl⟩ := h
  refine ⟨l.map e,?_,by rw [← map_list_sum,hl.2]⟩
  intro b hb
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hb
  exact (he u).mpr (hl.1 _ hu)

theorem criterion (r : ℤ) :
    U.occurs r ↔ (U.d:ℤ)+length Ω U.γ ≤ U.w-2*r := by
  apply cost Ω U.minimal U.w _ U.occurs U.sources.invariant U.ambient U.restrict
    (charge_parity U.τ U.odd _ _ U.weight) _ r
  intro t h
  apply U.evaluate
  intro c hc
  obtain ⟨e,he,rfl⟩ := U.conjugates c hc
  exact h e he

def threshold : ℤ := (U.w-U.d-length Ω U.γ)/2

theorem upto (r : ℤ) : U.occurs r ↔ r ≤ U.threshold := by
  rw [U.criterion,threshold]
  omega

end Constituent

/-- The nonzero object has at least one simple constituent. Splitting
and lifting of the direct-sum decomposition are external here. -/
theorem minimum {J : Type*} [Fintype J] [Nonempty J] (M : J → Constituent Ω)
    (effective : ℤ → Prop) (lift : ∀ r, effective r ↔ ∀ j, (M j).occurs r)
    (r : ℤ) : effective r ↔ r ≤ Finset.univ.inf' Finset.univ_nonempty
      (fun j => (M j).threshold) := by
  simp only [lift,Constituent.upto,Finset.le_inf'_iff,Finset.mem_univ,forall_const]

end Nilsson.Effective

#print axioms Nilsson.Effective.Constituent.common
#print axioms Nilsson.Effective.Constituent.criterion
#print axioms Nilsson.Effective.minimum
