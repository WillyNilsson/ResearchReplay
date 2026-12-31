module

public import Nilsson.LengthsCounts

/-!
Finite abelian two-groups are determined by the sizes of their
subgroups killed by each power of two.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Lengths

open Symplectic Finset
open scoped Classical

variable {H G : Type} [AddCommGroup H] [AddCommGroup G]

section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem reindex (d : ι → ℕ) (e : κ → ℕ)
    (h : ∀ j, mult d j = mult e j) : Nonempty (Product d ≃+ Product e) := by
  let f (j : ℕ) : {i // d i = j} ≃ {i // e i = j} := Fintype.equivOfCardEq (h j)
  let a := (Equiv.sigmaFiberEquiv d).symm.trans
    ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv e))
  have ha (i : ι) : e (a i) = d i := (f (d i) ⟨i,rfl⟩).property
  let U := fun i => ZMod (2^(e i))
  let p : Product e ≃+ (∀ i, U (a i)) :=
    { toEquiv := (Equiv.piCongrLeft U a).symm
      map_add' := fun _ _ => rfl }
  let q : (∀ i, U (a i)) ≃+ Product d :=
    AddEquiv.piCongrRight fun i =>
      (ZMod.ringEquivCongr (show 2^(e (a i)) = 2^(d i) by rw [ha])).toAddEquiv
  exact ⟨(p.trans q).symm⟩

theorem mult_zero (d : ι → ℕ) (hd : ∀ i, 0 < d i) : mult d 0 = 0 := by
  have h (i : ι) := (hd i).ne'
  simp [mult,h]

theorem multiplicities (d : ι → ℕ) (e : κ → ℕ)
    (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    (h : ∀ j, Nat.card (Tor (Product d) j) = Nat.card (Tor (Product e) j)) :
    ∀ j, mult d j = mult e j := by
  have eq (j : ℕ) : size d j = size e j := by
    have hu := h j
    rw [tor_product,tor_product] at hu
    exact (Nat.pow_right_inj (by decide : 1 < 2)).mp hu
  rintro (_|j)
  · rw [mult_zero d hd,mult_zero e he]
  exact mult_eq d e eq j

end

def Primary (H : Type) [AddCommGroup H] := ∀ v : H, ∃ d : ℕ, (2^d : ℕ) • v = 0

theorem bounded [Finite H] (primary : Primary H) :
    ∃ q : ℕ, ∀ v : H, (2^q : ℕ) • v = 0 := by
  let _ := Fintype.ofFinite H
  choose d hd using primary
  refine ⟨Finset.univ.sup d,fun v => ?_⟩
  have he : d v ≤ Finset.univ.sup d := Finset.le_sup (f := d) (Finset.mem_univ v)
  obtain ⟨k,hk⟩ := pow_dvd_pow 2 he
  rw [hk,mul_comm,mul_smul,hd,smul_zero]

theorem decompose [Finite H] (primary : Primary H) :
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℕ),
      (∀ i, 0 < d i) ∧ Nonempty (Product d ≃+ H) := by
  obtain ⟨q,hq⟩ := bounded primary
  obtain ⟨ι,fi,d,_,hs⟩ := Selmer.cyclic_powers H q hq
  exact ⟨ι,fi,fun i => d i + 1,fun _ => Nat.succ_pos _,hs⟩

theorem determine [Finite H] [Finite G] (hp : Primary H) (gp : Primary G) :
    Nonempty (H ≃+ G) ↔ ∀ j, Nat.card (Tor H j) = Nat.card (Tor G j) := by
  constructor
  · rintro ⟨e⟩
    exact tor_card e
  intro h
  obtain ⟨ι,fi,d,hd,⟨u⟩⟩ := decompose hp
  obtain ⟨κ,fk,e,he,⟨v⟩⟩ := decompose gp
  have eq := multiplicities d e hd he fun j =>
    (tor_card u j).trans ((h j).trans (tor_card v j).symm)
  obtain ⟨a⟩ := reindex d e eq
  exact ⟨(u.symm.trans a).trans v⟩
end Nilsson.Lengths
