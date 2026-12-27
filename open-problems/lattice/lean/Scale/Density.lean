import Scale.Counting

/-! Probability lower bound for a prescribed row of the test matrix,
    expressed without rounding issues as a bound on cardinalities. -/
namespace Scale
open Finset
variable {L h : ℕ}

private theorem lower_term (L j : ℕ) (hj : j ≤ L) :
    (L-j)*L^j ≤ L*(L-1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have u : (L-(j+1))*L ≤ (L-j)*(L-1) := by
      have ha : L-(j+1)+1 = L-j := by omega
      have hb : L-1+1=L := by omega
      nlinarith only [congrArg (·*L) ha,congrArg ((L-j)*·) hb,show L-j ≤ L by omega]
    calc
      _ = ((L-(j+1))*L)*L^j := by rw [pow_succ]; ring
      _ ≤ ((L-j)*(L-1))*L^j := Nat.mul_le_mul_right _ u
      _ = ((L-j)*L^j)*(L-1) := by ring
      _ ≤ (L*(L-1)^j)*(L-1) := Nat.mul_le_mul_right _ (ih (by omega))
      _ = _ := by rw [pow_succ,mul_assoc]

private theorem half_bound (hL : 0 < L) (j : ℕ) (hj : 2*j ≤ L) :
    L^j ≤ 2*(L-1)^j := by
  apply Nat.le_of_mul_le_mul_left _ hL
  calc
    _ ≤ 2*(L-j)*L^j := Nat.mul_le_mul_right _ (by omega)
    _ = 2*((L-j)*L^j) := mul_assoc _ _ _
    _ ≤ 2*(L*(L-1)^j) := Nat.mul_le_mul_left _ (lower_term _ _ (by omega))
    _ = _ := by ring

def density (L : ℕ) := (2*L)*(4*2^(L-1))

private theorem ratio (hL : 0 < L) {m : ℕ} (hm : m ≤ L-1) :
    (2*L)^(m+1) ≤ density L * (L-1)^m := by
  have hc : L^m ≤ 4*(L-1)^m := by
    have H := Nat.mul_le_mul (half_bound hL (m/2) (by omega))
      (half_bound hL (m-m/2) (by omega))
    rw [← pow_add, mul_mul_mul_comm 2 _ 2, ← pow_add,
        show m/2+(m-m/2)=m by omega] at H
    exact H
  rw [pow_succ', mul_pow]
  calc
    _ ≤ (2*L)*(2^(L-1)*(4*(L-1)^m)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hm) hc)
    _ = _ := by unfold density; ring

abbrev Symbol (L : ℕ) := Bool × Fin L
abbrev Row (L h : ℕ) := Fin h → Symbol L

def mode {L : ℕ} (x : Symbol L) : Mode :=
  if x.2.val=0 then Mode.sum else if x.1 then Mode.read else Mode.skip

def matchSet (hL : 0 < L) (d : Fin h) (s : Finset (Fin h)) (i : Fin h) :
    Finset (Symbol L) :=
  if i=d then {(false,⟨0,hL⟩)}
  else if i ∈ s then ({decide (i<d)} : Finset Bool) ×ˢ
    ((univ : Finset (Fin L)).erase ⟨0,hL⟩)
  else univ

def allowed (hL : 0 < L) (d : Fin h) (s : Finset (Fin h)) : Finset (Row L h) :=
  Fintype.piFinset (matchSet hL d s)

theorem allowed_mass (hL : 0 < L) {d : Fin h} {s : Finset (Fin h)}
    (hd : d ∉ s) (hs : s.card ≤ L-1) :
    Fintype.card (Row L h) ≤ density L * (allowed hL d s).card := by
  let f (i : Fin h) := (matchSet hL d s i).card
  let u := insert d s
  have a : ∏ i ∈ u, f i = (L-1)^s.card := by
    have H : ∏ i ∈ s, f i = (L-1)^s.card := by
      apply prod_eq_pow_card
      intro i hi
      have hne : i ≠ d := by rintro rfl; contradiction
      simp only [f,matchSet,if_neg hne,if_pos hi,card_product,
        card_erase_of_mem (mem_univ _),card_singleton,card_univ,
        Fintype.card_fin,one_mul]
    unfold u
    rw [prod_insert hd,H]
    simp [f,matchSet]
  have b : ∏ i ∈ univ \ u, f i = (2*L)^(univ \ u).card := by
    apply prod_eq_pow_card
    intro i hi
    have hh := (mem_sdiff.mp hi).2
    simp only [u,mem_insert,not_or] at hh
    simp [f,matchSet,hh.1,hh.2,Symbol,Fintype.card_prod]
  have c : h = (univ \ u).card + (s.card+1) := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ, Fintype.card_fin]
    have cc : u.card ≤ h := by simpa using card_le_univ u
    have cu : u.card=s.card+1 := card_insert_of_notMem hd
    omega
  have eq : Fintype.card (Row L h) = (2*L)^h := by
    simp [Row,Symbol,Fintype.card_prod]
  rw [eq,allowed,Fintype.card_piFinset,← prod_sdiff (subset_univ u),a,b]
  conv_lhs => rw [c,pow_add]
  exact (Nat.mul_le_mul_left _ (ratio hL hs)).trans (by rw [mul_left_comm])

end Scale
