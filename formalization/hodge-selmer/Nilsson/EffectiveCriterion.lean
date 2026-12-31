module

public import Nilsson.EffectiveCost

/-!
# An effective realization criterion using tensor diagrams

Necessity uses the restriction of the given realization to derived
intertwiners. In the converse direction a tensor-closed supply of
CM sources suffices. The two geometric inputs concern different maps.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Effective

variable {Γ : Type*} [AddCommGroup Γ] (Ω : Set Γ)

theorem conjugate (e : Γ ≃+ Γ) (he : ∀ c, e c ∈ Ω ↔ c ∈ Ω)
    (γ : Γ) (hg : ∃ w, Writes Ω γ w) : length Ω (e γ) = length Ω γ := by
  have move (f : Γ ≃+ Γ) (hf : ∀ c, f c ∈ Ω → c ∈ Ω) {x : Γ} {l : List Γ}
      (hl : Writes Ω (f x) l) : Writes Ω x (l.map f.symm) := by
    constructor
    · intro c hc
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
      exact hf _ (by rw [f.apply_symm_apply]; exact hl.1 a ha)
    rw [← map_list_sum,hl.2,f.symm_apply_apply]
  obtain ⟨l,hl,heq⟩ := shortest Ω hg
  have hb : Writes Ω (e γ) (l.map e) := by
    constructor
    · intro c hc
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
      exact (he a).mpr (hl.1 _ ha)
    rw [← map_list_sum,hl.2]
  obtain ⟨k,hk,hk'⟩ := shortest Ω ⟨_,hb⟩
  apply le_antisymm
  · exact (length_le Ω hb).trans (by rw [List.length_map,heq])
  · exact (length_le Ω (move e (fun c => (he c).mp) hk)).trans
      (by rw [List.length_map,hk'])

/-- Realizability of each degree-one letter and the Lefschetz class
in the fixed sources. Products are allowed and the unit is present. -/
structure Sources where
  has : Γ → ℤ → Prop
  unit : has 0 0
  letter : ∀ c ∈ Ω, has c 1
  tate : has 0 2
  tensor : ∀ c d i j, has c i → has d j → has (c+d) (i+j)

namespace Sources

variable {Ω} (D : Sources Ω)

theorem word (l : List Γ) (hl : ∀ c ∈ l, c ∈ Ω) : D.has l.sum l.length := by
  induction l with
  | nil => exact D.unit
  | cons c l ih =>
    have h := D.tensor _ _ _ _ (D.letter c (hl c (List.mem_cons_self ..)))
      (ih fun d hd => hl d (List.mem_cons_of_mem _ hd))
    rw [List.sum_cons,List.length_cons,Nat.cast_succ,add_comm (l.length : ℤ)]
    exact h

theorem pad {γ n} (h : D.has γ n) (j : ℕ) : D.has γ (n+2*j) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    have he := D.tensor _ _ _ _ ih D.tate
    rw [add_zero] at he
    rw [Nat.cast_succ,mul_add,mul_one,← add_assoc]
    exact he

end Sources

variable {K E S : Type*} [Field K] [AddCommGroup E] [Module K E]
    {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]

/-- A nonzero projection to the desired central character together with
a spanning family of homogeneous tensor diagrams. -/
structure Detected (ρ : S → E →ₗ[K] E) (σ : ∀ n, S → V n →ₗ[K] V n)
    (d a : ℕ) (γ : Γ) where
  f : E →ₗ[K] V a
  family : Set (E →ₗ[K] V a)
  span : f ∈ Submodule.span K family
  π : (E →ₗ[K] V a) →ₗ[K] (E →ₗ[K] V a)
  active : π f ≠ 0
  diagrams : ∀ g ∈ family, ∃ δ, Nonempty (Diagram Ω ρ σ d a g δ) ∧ (δ ≠ γ → π g = 0)

/-- Theorem cost at the level of a simple constituent. The input
`parity` is the action of the Hodge circle at −1. The input
`evaluate` is the descent and split evaluation from a realized CM
source of the matching character and weight. -/
theorem cost {ρ : S → E →ₗ[K] E} {σ : ∀ n, S → V n →ₗ[K] V n}
    {d : ℕ} (hm : Minimal ρ σ d)
    (w : ℤ) (γ : Γ) (occurs : ℤ → Prop) (D : Sources Ω)
    (ambient : ∃ a, Nonempty (Detected Ω ρ σ d a γ))
    (restrict : ∀ r, occurs r → ∃ a : ℕ, (a : ℤ) ≤ w-2*r ∧ Nonempty (Detected Ω ρ σ d a γ))
    (parity : ∀ l, Writes Ω γ l → ∃ j : ℤ, w-d = (l.length : ℤ)+2*j)
    (evaluate : ∀ r, D.has γ (w-2*r-d) → occurs r)
    (r : ℤ) : occurs r ↔ (d:ℤ) + (length Ω γ : ℤ) ≤ w-2*r := by
  constructor
  · intro h
    obtain ⟨a,ha,⟨B⟩⟩ := restrict r h
    have hc := (of_span hm B.π B.active B.span B.diagrams).2
    omega
  · intro h
    obtain ⟨a,⟨B⟩⟩ := ambient
    obtain ⟨l,hl,he⟩ := shortest Ω (of_span hm B.π B.active B.span B.diagrams).1
    obtain ⟨j,hj⟩ := parity l hl
    have hc := D.pad (D.word l hl.1) (j-r).toNat
    apply evaluate
    rw [hl.2,show (l.length : ℤ)+2*(↑(j-r).toNat:ℤ) = w-2*r-d by omega] at hc
    exact hc

end Nilsson.Effective

#print axioms Nilsson.Effective.conjugate
#print axioms Nilsson.Effective.cost
