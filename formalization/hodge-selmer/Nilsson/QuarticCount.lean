module

public import Nilsson.QuarticEncode
public import Nilsson.BitFactor
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Ring

/-! Exact cardinality of separable binary quartics of type (1,3)
in the five additive coefficient coordinates. -/

@[expose] public section
noncomputable section
namespace Nilsson.Bit
open Polynomial
open scoped Classical

variable {k : Type*} [Field k]

theorem decode (g : k[X]) (h : root13 g) : ∃ x : ProjectiveData k, encode x = g := by
  have hn : g ≠ 0 := by
    rintro rfl
    simp [root13] at h
  have hl := leadingCoeff_ne_zero.mpr hn
  let a := Units.mk0 _ hl
  let f := C g.leadingCoeff⁻¹ * g
  have hm : f.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hl)
  have he : C (a : k) * f = g := by
    change C g.leadingCoeff * (C g.leadingCoeff⁻¹ * g) = g
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hl,map_one,one_mul]
  have hd : f.natDegree = g.natDegree := natDegree_C_mul (inv_ne_zero hl)
  have hu : IsUnit (C g.leadingCoeff⁻¹) := (isUnit_iff_ne_zero.mpr (inv_ne_zero hl)).map C
  have hr (t : k) : f.IsRoot t ↔ g.IsRoot t := by simp [IsRoot,f,hl]
  rcases h with ⟨hg,hi⟩|⟨hg,hs,t,ht,h₁⟩
  · have hi' : Irreducible f := (associated_unit_mul_right g _ hu).irreducible hi
    refine ⟨(a,none,⟨f,hm,hi',hd.trans hg⟩),?_⟩
    change C (a : k) * (1*f) = g
    rw [one_mul,he]
  have ht' := (hr t).mpr ht
  have hs' : f.Separable := Separable.unit_mul hu hs
  obtain ⟨p,hp,hi,deg,hf⟩ := ShaBase.Pencil.Model.factor f hm (hd.trans hg) t ht'
    (fun s hs => h₁ s ((hr s).mp hs)) (ShaBase.Pencil.simple_of_separable _ hs' _ ht')
  refine ⟨(a,some t,⟨p,hp,hi,deg⟩),?_⟩
  change C (a : k) * ((X-C t)*p) = g
  rw [← hf,he]

abbrev Quartics (k : Type*) [Field k] := ↥(degreeLT k 5)
abbrev Type13 (k : Type*) [Field k] := {p : Quartics k // root13 p.val}

theorem quartics_count (k : Type*) [Field k] :
    Nat.card (Quartics k) = Nat.card k ^ 5 := by
  rw [Nat.card_congr (degreeLTEquiv k 5).toEquiv,Nat.card_fun,Nat.card_fin]

theorem mem_quartics (g : k[X]) (h : root13 g) : g ∈ degreeLT k 5 := by
  have hn : g ≠ 0 := by
    rintro rfl
    simp [root13] at h
  rw [mem_degreeLT,← natDegree_lt_iff_degree_lt hn]
  rcases h with ⟨hg,_⟩|⟨hg,_⟩ <;> omega

theorem type13_count (k : Type*) [Field k] [Finite k] :
    3 * Nat.card (Type13 k) = (Nat.card k - 1)*(Nat.card k + 1)*(Nat.card k^3-Nat.card k) := by
  let f : ProjectiveData k → Type13 k := fun x =>
    ⟨⟨encode x,mem_quartics _ (encoded x)⟩,encoded x⟩
  have hi : Function.Injective f :=
    fun _ _ he => encode_injective (congrArg (fun z : Type13 k => z.val.val) he)
  have hs : Function.Surjective f := by
    rintro ⟨⟨p,hp⟩,h⟩
    obtain ⟨x,hx⟩ := decode _ h
    exact ⟨x,Subtype.ext (Subtype.ext hx)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)]
  unfold ProjectiveData
  have hc : Nat.card (Option k) = Nat.card k + 1 := by
    let := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_option]
  rw [Nat.card_prod,Nat.card_prod,Nat.card_units,hc,← cubic_count k]
  ring

end Nilsson.Bit
end
