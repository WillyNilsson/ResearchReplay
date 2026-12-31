module

public import Nilsson.FiniteCycleExterior

/-! # The signs of permutations preserving unordered symplectic pairs -/

@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle.Exterior

open Finset Equiv

def block (K : Type*) [Field K] (a b : Bool) : K :=
  if a = b then 0 else if a then -1 else 1

theorem block_sign (K : Type*) [Field K] (e : Perm Bool) :
    block K (e false) (e true) = ((e.sign : ℤ) : K) := by
  have hn := e.injective.ne (show false ≠ true by decide)
  by_cases h : e false = false
  · have he : e = 1 := by
      ext b
      cases b
      · exact h
      · change e true = true
        rw [h] at hn
        cases hb : e true <;> simp_all
    simp [he,block]
  have he : e = Equiv.swap false true := by
    ext b
    cases b
    · cases hb : e false <;> simp_all
    · cases hb : e true <;> cases hc : e false <;> simp_all
  rw [he,Perm.sign_swap (by decide)]
  simp [block]

variable {J : Type*} [Fintype J] [DecidableEq J]

def Paired (σ : Perm (J × Bool)) : Prop :=
  ∀ i, (σ (i,false)).1 = (σ (i,true)).1

omit [DecidableEq J] in
theorem Paired.factor {σ : Perm (J × Bool)} (h : Paired σ) :
    ∃ (e : Perm J) (p : J → Perm Bool),
      σ = prodCongrLeft (fun _ : Bool => e) * prodCongrRight p := by
  let L : J → J := fun i => (σ (i,false)).1
  let R : J → Bool → Bool := fun i a => (σ (i,a)).2
  have hl (i : J) (b : Bool) : (σ (i,b)).1 = L i := by
    cases b
    · rfl
    · exact (h i).symm
  have hL : Function.Surjective L := by
    intro i
    obtain ⟨⟨j,b⟩,he⟩ := σ.surjective (i,false)
    exact ⟨j,by rw [← hl j b,he]⟩
  have hR (i : J) : Function.Injective (R i) := by
    intro a b he
    have hh := σ.injective (show σ (i,a) = σ (i,b) from
      Prod.ext ((hl i a).trans (hl i b).symm) he)
    exact congrArg Prod.snd hh
  refine ⟨Equiv.ofBijective L ⟨Finite.injective_iff_surjective.mpr hL,hL⟩,
    fun i => Equiv.ofBijective (R i) ⟨hR i,Finite.injective_iff_surjective.mp (hR i)⟩,?_⟩
  ext ⟨i,b⟩
  · exact hl i b
  · rfl

theorem Paired.sign {σ : Perm (J × Bool)} (h : Paired σ) (K : Type*) [Field K] :
    (∏ i, block K (σ (i,false)).2 (σ (i,true)).2) = ((σ.sign : ℤ) : K) := by
  obtain ⟨e,p,he⟩ := h.factor
  rw [he,Perm.sign_mul,Perm.sign_prodCongrLeft,Perm.sign_prodCongrRight,
    Fintype.prod_bool,Int.units_mul_self,one_mul]
  change (∏ i, block K (p i false) (p i true)) =
    (((Units.coeHom ℤ) (∏ i, (p i).sign)) : K)
  rw [map_prod,Int.cast_prod]
  exact prod_congr rfl fun i _ => block_sign K (p i)

end Nilsson.FiniteCycle.Exterior

#print axioms Nilsson.FiniteCycle.Exterior.Paired.factor
#print axioms Nilsson.FiniteCycle.Exterior.Paired.sign
