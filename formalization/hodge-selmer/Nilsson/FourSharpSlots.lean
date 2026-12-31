module

public import Nilsson.FourSharpSupport

/-! # Obtaining the lattice charge by counting labelled slots -/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp

open Finset
open scoped Classical

variable {V K : Type*} [Field K] [Fintype V] {U : Type} [Fintype U]

theorem Generated.weaken {p q : ∀ (U : Type) [Fintype U], Tensor K V U → Prop}
    {P D : V → V → K} {T : Tensor K V U}
    (h : Generated p P D T) (sub : ∀ (U : Type) [Fintype U] (A : Tensor K V U), p U A → q U A) :
    Generated q P D T := by
  induction h with
  | start h => exact .start (sub _ _ h)
  | scalar c => exact .scalar c
  | inverse => exact .inverse
  | pairing => exact .pairing
  | zero => exact .zero
  | add _ _ h g => exact .add h g
  | scale c _ h => exact .scale c h
  | prod _ _ h g => exact .prod h g
  | perm e _ h => exact .perm e h
  | trace _ h => exact .trace h

namespace Lattice

variable {I J : Type*} [Fintype I]

def amount (f : U → Option (Emb I)) (σ : Emb I) := #{i | f i = some σ}

def axis (tag : V → Option (Emb I)) (v : V) : X I :=
  fun i => (if tag v = some (i,false) then (1:ℤ) else 0) -
    (if tag v = some (i,true) then (1:ℤ) else 0)

omit [Fintype V] [Fintype I] in
theorem axis_slot (tag : V → Option (Emb I)) (v : V) (i : I) : |axis tag v i| ≤ 1 := by
  unfold axis
  rw [abs_le]
  split <;> split <;> omega

omit [Fintype I] in
theorem amount_eq (f : U → Option (Emb I)) (σ : Emb I) :
    amount f σ = ∑ i, if f i = some σ then 1 else 0 := by
  rw [← sum_filter]
  simp [amount]

omit [Fintype I] in
theorem amount_orbit (f : U → Option (Emb I)) (σ τ : Emb I)
    (e : Equiv.Perm U) (h : ∀ i, f i = some σ ↔ f (e i) = some τ) :
    amount f σ = amount f τ := by
  rw [amount_eq,amount_eq,← Equiv.sum_comp e (fun i => if f i = some τ then 1 else 0)]
  exact sum_congr rfl fun i _ => if_congr (h i) rfl rfl

theorem amount_le (f : U → Option (Emb I)) : ∑ σ, amount f σ ≤ Fintype.card U := by
  simp_rw [amount_eq]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : U, 1 := by
      apply sum_le_sum
      intro i _
      cases h : f i <;> simp
    _ = _ := by simp

omit [Fintype V] [Fintype I] in
theorem weight_amount (tag : V → Option (Emb I)) (x : U → V) (d : ℕ) (a : Counts I)
    (h : ∀ σ, amount (tag ∘ x) σ = d * a σ) :
    weight (axis tag) x = d • charge a := by
  ext i
  have he (σ) : (∑ j, if tag (x j) = some σ then (1:ℤ) else 0) = (d:ℤ) * a σ := by
    have hh := congrArg (Nat.cast (R:=ℤ)) (h σ)
    rw [amount_eq] at hh
    simpa using hh
  rw [weight,Finset.sum_apply,Pi.smul_apply,nsmul_eq_mul,charge,mul_sub]
  simp only [axis,sum_sub_distrib,he]

namespace Data
variable (A : Data I J)

/-- A split determinant has whole standard or dual modules in
each marked block. Its stabilizer transports the corresponding
blocks. The trivial slots need no bound or labels. -/
def Blocks (j : J) (f : U → Option (Emb I)) : Prop :=
  Fintype.card U = A.rank j ∧ (∀ σ, A.d ∣ amount f σ) ∧
  ∀ σ τ, A.same j σ τ → ∃ e : Equiv.Perm U, ∀ i, f i = some σ ↔ f (e i) = some τ

omit [Fintype V] in
theorem layout (tag : V → Option (Emb I)) (x : U → V) {j : J}
    (hd : 0 < A.d) (h : A.Blocks j (tag ∘ x)) :
    ∃ a : Counts I, (∀ σ τ, A.same j σ τ → a σ = a τ) ∧
      A.d * size a ≤ A.rank j ∧ weight (axis tag) x = A.d • charge a := by
  obtain ⟨len,h,hg⟩ := h
  choose a ha using h
  refine ⟨a,?_,?_,weight_amount tag x _ _ ha⟩
  · intro σ τ e
    obtain ⟨p,hp⟩ := hg σ τ e
    have he := amount_orbit _ _ _ p hp
    rw [ha,ha] at he
    exact Nat.eq_of_mul_eq_mul_left hd he
  rw [size,mul_sum,← len]
  simp_rw [← ha]
  exact amount_le _

def Raw (K : Type*) [Field K] (tag : V → Option (Emb I)) (r : ℕ)
    (U : Type) [Fintype U] (T : Tensor K V U) : Prop :=
  ∀ x, T x ≠ 0 →
    (Fintype.card U ≤ r ∧ ∀ i, (A.d:ℤ) ∣ weight (axis tag) x i) ∨
    (∃ j, A.Blocks j (tag ∘ x))

theorem test {P D : V → V → K} (tag : V → Option (Emb I)) {r : ℕ}
    (hr : r < A.d) (hp : Neutral (axis tag) P) (hd : Neutral (axis tag) D)
    {T : Tensor K V U} (h : Generated (A.Raw K tag r) P D T)
    {i : I} {x : U → V} (hx : T x ≠ 0) (he : weight (axis tag) x = A.d • basis i) :
    basis i ∈ A.Y := by
  have ht : Generated (A.Inputs K (axis tag) r) P D T := by
    apply h.weaken
    intro W _ B hB y hy
    rcases hB y hy with h'|⟨j,hj⟩
    · exact Or.inl h'
    exact Or.inr ⟨j,A.layout tag y (by omega) hj⟩
  have hh := obstruction hr (axis_slot tag) hp hd ht x hx
  rwa [he,A.scaled_iff (by omega)] at hh

end Data
end Lattice
end Nilsson.FourSharp

#print axioms Nilsson.FourSharp.Lattice.weight_amount
#print axioms Nilsson.FourSharp.Lattice.Data.layout
#print axioms Nilsson.FourSharp.Lattice.Data.test
