module

public import Nilsson.LengthsShapes

/-!
A finite list with even lower multiplicities can be paired after
removing at most one top factor.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Lengths

open Symplectic Finset
open scoped Classical

variable {H G : Type} [AddCommGroup H] [AddCommGroup G]

variable {ι : Type} [Fintype ι]

abbrev Full (L c : ℕ) := Fin c → ZMod (2^L)

def combined (L c : ℕ) (e : ι → ℕ) : Fin c ⊕ ι ⊕ ι → ℕ :=
  Sum.elim (fun _ => L) (Sum.elim e e)

def combine (L c : ℕ) (e : ι → ℕ) :
    Product (combined L c e) ≃+ Full L c × Product e × Product e :=
  let Z := fun i => ZMod (2^(combined L c e i))
  let p : Product (combined L c e) ≃+
      Full L c × (∀ i : ι ⊕ ι, Z (Sum.inr i)) :=
    { toEquiv := Equiv.sumPiEquivProdPi Z
      map_add' := fun _ _ => rfl }
  let q : (∀ i : ι ⊕ ι, Z (Sum.inr i)) ≃+ Product e × Product e :=
    { toEquiv := Equiv.sumPiEquivProdPi (fun i => Z (Sum.inr i))
      map_add' := fun _ _ => rfl }
  p.trans ((AddEquiv.refl _).prodCongr q)

theorem mult_sum (e : ι → ℕ) (j : ℕ) :
    mult e j = ∑ i, if e i = j then 1 else 0 := by
  simp only [mult,Fintype.card_subtype,sum_boole,Nat.cast_id]

theorem mult_combined (L c : ℕ) (e : ι → ℕ) (j : ℕ) :
    mult (combined L c e) j = (if L = j then c else 0) + 2 * mult e j := by
  rw [mult_sum,mult_sum,Fintype.sum_sum_type,Fintype.sum_sum_type,Nat.two_mul]
  apply congrArg₂ Nat.add
  · change (∑ _ : Fin c, if L = j then 1 else 0) = _
    by_cases h : L = j <;> simp [h]
  rfl

abbrev Half (d : ι → ℕ) (L : ℕ) := Σ j : Fin L, Fin (mult d (j.val+1) / 2)

def length (d : ι → ℕ) (L : ℕ) (x : Half d L) := x.1.val + 1

theorem mult_length (d : ι → ℕ) (L : ℕ) (j : ℕ) (hj : j < L) :
    mult (length d L) (j+1) = mult d (j+1) / 2 := by
  rw [mult_sum]
  unfold length
  rw [Fintype.sum_sigma,Finset.sum_eq_single (⟨j,hj⟩ : Fin L)]
  · simp
  · intro i _ hi
    have hn : i.val ≠ j := fun he => hi (Fin.ext he)
    simp [hn]
  · simp

theorem mult_upper (d : ι → ℕ) (L : ℕ) (h : ∀ i, d i ≤ L) (j : ℕ) (hj : L < j) :
    mult d j = 0 := by
  rw [mult_sum]
  exact Finset.sum_eq_zero fun i _ => ite_eq_right (h i |>.trans_lt hj).ne

def Paired (L : ℕ) (d : ι → ℕ) :=
  (∀ i, 0 < d i ∧ d i ≤ L) ∧ (∀ j, j < L → Even (mult d j))

theorem paired_shape (d : ι → ℕ) (L : ℕ) (hl : 0 < L) (h : Paired L d) :
    Nonempty (Product d ≃+ Full L (mult d L % 2) ×
      Product (length d L) × Product (length d L)) := by
  let c := mult d L % 2
  let e := length d L
  have he (i : Half d L) : 0 < e i ∧ e i ≤ L := ⟨Nat.succ_pos _,i.1.isLt⟩
  suffices hh : ∀ j, mult d j = mult (combined L c e) j by
    obtain ⟨u⟩ := reindex _ _ hh
    exact ⟨u.trans (combine L c e)⟩
  intro j
  rw [mult_combined]
  cases j with
  | zero =>
    rw [mult_zero d (fun i => (h.1 i).1),mult_zero e (fun i => (he i).1),ite_eq_right hl.ne']
  | succ j =>
    rcases lt_or_ge j L with hj|hj
    · have hmul : mult e (j+1) = mult d (j+1)/2 := mult_length d L j hj
      rw [hmul]
      by_cases hz : L = j+1
      · rw [ite_eq_left hz,← hz]
        exact (Nat.mod_add_div _ _).symm
      rw [ite_eq_right hz,zero_add]
      obtain ⟨a,ha⟩ := h.2 (j+1) (by omega)
      omega
    rw [mult_upper d L (fun i => (h.1 i).2) _ (by omega),
      mult_upper e L (fun i => (he i).2) _ (by omega),ite_eq_right (by omega : L ≠ j+1)]

end Nilsson.Lengths
