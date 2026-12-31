module

public import Nilsson.PlaneRational

/-!
Two-primary torsion counts determine every cyclic multiplicity.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Lengths

open Symplectic Finset
open scoped Classical

variable {H G : Type} [AddCommGroup H] [AddCommGroup G]

abbrev Tor (H : Type) [AddCommGroup H] (j : ℕ) := {v : H // (2^j : ℕ) • v = 0}

theorem tor_card (e : H ≃+ G) (j : ℕ) : Nat.card (Tor H j) = Nat.card (Tor G j) := by
  refine Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun x => ?_)
  change (2^j : ℕ) • x = 0 ↔ (2^j : ℕ) • e x = 0
  rw [← map_nsmul,← map_zero e,e.injective.eq_iff]

theorem tor_prod (H G : Type) [AddCommGroup H] [AddCommGroup G] (j : ℕ) :
    Nat.card (Tor (H × G) j) = Nat.card (Tor H j) * Nat.card (Tor G j) := by
  let e : Tor (H × G) j ≃ Tor H j × Tor G j :=
    { toFun := fun x => (⟨x.val.1,congrArg Prod.fst x.property⟩,
        ⟨x.val.2,congrArg Prod.snd x.property⟩)
      invFun := fun x => ⟨(x.1.val,x.2.val),Prod.ext x.1.property x.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (Nat.card_prod _ _)

theorem tor_cyclic (m j : ℕ) :
    Nat.card (Tor (ZMod (2^m)) j) = 2^(min m j) := by
  rcases le_total m j with h|h
  · have hs : ∀ x : ZMod (2^m), (2^j : ℕ) • x = 0 := by
      intro x
      rw [nsmul_eq_mul,(ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow _ h),zero_mul]
    rw [min_eq_left h,Nat.card_congr (Equiv.subtypeUnivEquiv hs),Nat.card_eq_fintype_card,
      ZMod.card]
  obtain ⟨f,hi,hu⟩ := std (2^j) (2^m) (pow_dvd_pow _ h)
  let g : ZMod (2^j) → Tor (ZMod (2^m)) j := fun x =>
    ⟨f x,by rw [← map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero]⟩
  have hb : Function.Bijective g :=
    ⟨fun _ _ he => hi (congrArg Subtype.val he),fun x => by
      obtain ⟨t,ht⟩ := hu x.val x.property
      exact ⟨t,Subtype.ext ht⟩⟩
  rw [min_eq_right h,← Nat.card_congr (Equiv.ofBijective g hb),Nat.card_eq_fintype_card,ZMod.card]

variable {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev Product (d : ι → ℕ) := ∀ i, ZMod (2^(d i))

def size (d : ι → ℕ) (j : ℕ) := ∑ i, min (d i) j

def mult (d : ι → ℕ) (j : ℕ) := Fintype.card {i // d i = j}

def tail (d : ι → ℕ) (j : ℕ) := Fintype.card {i // j < d i}

theorem tor_product (d : ι → ℕ) (j : ℕ) : Nat.card (Tor (Product d) j) = 2^(size d j) := by
  let e : Tor (Product d) j ≃ ∀ i, Tor (ZMod (2^(d i))) j :=
    (Equiv.subtypeEquivRight (fun _ => funext_iff)).trans
      (Equiv.subtypePiEquivPi (p := fun i (x : ZMod (2^(d i))) => (2^j : ℕ) • x = 0))
  rw [Nat.card_congr e,Nat.card_pi]
  simp only [tor_cyclic,Finset.prod_pow_eq_pow_sum,size]

theorem size_succ (d : ι → ℕ) (j : ℕ) : size d (j+1) = size d j + tail d j := by
  have h (i : ι) : min (d i) (j+1) = min (d i) j + if j < d i then 1 else 0 := by
    split <;> omega
  simp only [size,tail,h,Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id,Fintype.card_subtype]

theorem tail_step (d : ι → ℕ) (j : ℕ) : tail d j = mult d (j+1) + tail d (j+1) := by
  have h (i : ι) : (if j < d i then 1 else 0) =
      (if d i = j+1 then 1 else 0) + if j+1 < d i then 1 else 0 := by
    split_ifs <;> omega
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h i)
  simpa only [tail,mult,Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id,Fintype.card_subtype]
    using he

theorem mult_eq (d : ι → ℕ) (e : κ → ℕ) (h : ∀ j, size d j = size e j) (j : ℕ) :
    mult d (j+1) = mult e (j+1) := by
  have he (k : ℕ) : tail d k = tail e k := by
    have := size_succ d k
    rw [h,h,size_succ] at this
    exact (Nat.add_left_cancel this).symm
  have hu := tail_step d j
  rw [he,he,tail_step] at hu
  exact (Nat.add_right_cancel hu).symm

end Nilsson.Lengths
