module

public import Nilsson.LengthsPair

/-!
The finite shape criterion in cor:allpowerssupport, including
the parity of the number of cyclic summands.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Lengths

open Symplectic Finset
open scoped Classical

variable {H G : Type} [AddCommGroup H] [AddCommGroup G]

variable {ι : Type} [Fintype ι]

def Shape (H : Type) [AddCommGroup H] (L c : ℕ) :=
  ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G),
    (∀ x : G, (2^L : ℕ) • x = 0) ∧ Nonempty (H ≃+ Full L c × G × G)

omit [Fintype ι] in
theorem product_killed (d : ι → ℕ) {L : ℕ} (h : ∀ i, d i ≤ L)
    (x : Product d) : (2^L : ℕ) • x = 0 := by
  funext i
  rw [Pi.smul_apply,nsmul_eq_mul,(ZMod.natCast_eq_zero_iff _ _).mpr
    (pow_dvd_pow _ (h i)),zero_mul,Pi.zero_apply]

theorem size_one (d : ι → ℕ) (h : ∀ i, 0 < d i) : size d 1 = Fintype.card ι := by
  have he (i : ι) : min (d i) 1 = 1 := min_eq_right (h i)
  simp [size,he]

theorem shape_invariants (d : ι → ℕ) (hd : ∀ i, 0 < d i) (L c : ℕ) (hl : 0 < L)
    (h : Shape (Product d) L c) :
    Paired L d ∧ mult d L % 2 = c % 2 ∧ Fintype.card ι % 2 = c % 2 := by
  obtain ⟨G,ag,fg,kill,⟨u⟩⟩ := h
  obtain ⟨κ,fi,m,hm,⟨e⟩⟩ := Selmer.cyclic_powers G L kill
  let a := fun i => m i + 1
  let b := combined L c a
  let w : Product d ≃+ Product b := u.trans
    (((AddEquiv.refl _).prodCongr (e.symm.prodCongr e.symm)).trans (combine _ _ _).symm)
  have he (i) : 0 < b i ∧ b i ≤ L := by
    rcases i with _|i|i
    · exact ⟨hl,le_rfl⟩
    · exact ⟨Nat.succ_pos _,hm i⟩
    exact ⟨Nat.succ_pos _,hm i⟩
  have eq := multiplicities d b hd (fun i => (he i).1) (tor_card w)
  have hj : size d 1 = size b 1 := by
    have hu := tor_card w 1
    rw [tor_product,tor_product] at hu
    exact (Nat.pow_right_inj (by decide : 1 < 2)).mp hu
  rw [size_one d hd,size_one b (fun i => (he i).1),Fintype.card_sum,Fintype.card_sum,
    Fintype.card_fin] at hj
  refine ⟨⟨fun i => ⟨hd i,?_⟩,fun j hlt => ?_⟩,?_,by omega⟩
  · by_contra! hgt
    have hz := (eq (d i)).trans (mult_upper _ _ (fun k => (he k).2) _ hgt)
    have hu : 0 < mult d (d i) := by
      have _ : Nonempty {k // d k = d i} := ⟨⟨i,rfl⟩⟩
      exact Fintype.card_pos
    exact hu.ne' hz
  · rw [eq,mult_combined,ite_eq_right hlt.ne',zero_add]
    exact ⟨_,Nat.two_mul _⟩
  rw [eq,mult_combined,ite_eq_left rfl]
  omega

theorem shape_necessary (d : ι → ℕ) (hd : ∀ i, 0 < d i) (L c : ℕ) (hl : 0 < L)
    (hc : c ≤ 1) (h : Shape (Product d) L c) :
    Paired L d ∧ mult d L % 2 = c ∧ Fintype.card ι % 2 = c := by
  simpa only [Nat.mod_eq_of_lt (by omega : c < 2)] using shape_invariants d hd L c hl h

theorem finite_support (d : ι → ℕ) (hd : ∀ i, 0 < d i) (L c : ℕ) (hl : 0 < L)
    (hc : c ≤ 1) :
    Shape (Product d) L c ↔ Paired L d ∧ mult d L % 2 = c ∧ Fintype.card ι % 2 = c := by
  refine ⟨shape_necessary d hd L c hl hc,?_⟩
  rintro ⟨hp,rfl,_⟩
  exact ⟨Product (length d L),inferInstance,inferInstance,
    product_killed _ (fun i => i.1.isLt),paired_shape d L hl hp⟩

theorem support_iff (d : ι → ℕ) (hd : ∀ i, 0 < d i) (L : ℕ) (hl : 0 < L) :
    (∃ c ≤ 1, Shape (Product d) L c) ↔ Paired L d := by
  constructor
  · rintro ⟨c,hc,h⟩
    exact (shape_necessary d hd L c hl hc h).1
  intro hp
  exact ⟨mult d L % 2,by omega,Product (length d L),inferInstance,inferInstance,
    product_killed _ (fun i => i.1.isLt),paired_shape d L hl hp⟩

end Nilsson.Lengths

