import Contour.Lamps
import Contour.Ordering
import Mathlib.Data.ZMod.Basic

/-!
# One level of the two-generator action

Permutations compose on the left. The shift T therefore subtracts one
from the cursor, and the conjugate by T^i reads the bit at offset i.
-/

noncomputable section
open Classical

namespace Contour
namespace Device
open Lamps

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Cursor (n : ℕ) := ZMod (4*n)
abbrev Tape (n : ℕ) := Cursor n → Bool
abbrev State (n M : ℕ) := Cursor n × Tape n × Box (Word n) M
abbrev Level (n M : ℕ) := Equiv.Perm (State n M)

variable {n M : ℕ}

def site (i : Fin n) : Cursor n := ↑((n : ℤ) + i.val)

theorem cast_distinct {i j : ℤ} (h : i ≠ j) (hs : (j-i).natAbs < 4*n) :
    (i : Cursor n) ≠ (j : Cursor n) := by
  intro he
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub i j (4*n)).mp he
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hs)
  omega

theorem site_ne {j : ℤ} (hj : j.natAbs < n) (i : Fin n) : site i ≠ (j : Cursor n) :=
  cast_distinct (by omega) (by omega)

theorem site_nonzero (i : Fin n) : site i ≠ 0 := by
  simpa only [Int.cast_zero] using site_ne (n := n) (j := 0) (by have := i.isLt; omega) i

theorem site_injective : Function.Injective (site (n := n)) := by
  intro i j he
  apply Fin.ext
  by_contra h
  exact cast_distinct (n := n) (i := (n : ℤ)+i.val) (j := (n : ℤ)+j.val)
    (by omega) (by omega) he

def remote (η : Tape n) : Word n := fun i ↦ η (site i)

def flip (z : Cursor n) (η : Tape n) : Tape n :=
  fun i ↦ if i = z then !(η i) else η i

@[simp] theorem flip_at (z : Cursor n) (η : Tape n) : flip z η z = !(η z) := by
  simp [flip]

theorem flip_else {i z : Cursor n} (η : Tape n) (h : i ≠ z) : flip z η i = η i := if_neg h

@[simp] theorem flip_twice (z : Cursor n) (η : Tape n) : flip z (flip z η) = η := by
  funext i
  by_cases hi : i = z <;> simp [flip,hi]

theorem flip_commute (i j : Cursor n) (η : Tape n) :
    flip i (flip j η) = flip j (flip i η) := by
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp only [flip] <;> split_ifs <;> rfl

theorem remote_fixed {z : Cursor n} (η : Tape n) (h : ∀ i, site i ≠ z) :
    remote (flip z η) = remote η :=
  funext fun i ↦ flip_else η (h i)

@[simp] theorem remote_zero (η : Tape n) : remote (flip 0 η) = remote η :=
  remote_fixed η site_nonzero

def update (δ : Bool) (z : Cursor n) (η : Tape n) (h : Box (Word n) M) :=
  if z = 0 ∧ η z = δ then lamp M (remote η) h else h

theorem update_else (δ : Bool) {z : Cursor n} (hz : z ≠ 0)
    (η : Tape n) (h : Box (Word n) M) : update δ z η h = h := by
  simp [update,hz]

private theorem update_inverse (δ : Bool) (z : Cursor n) (η : Tape n) (h : Box (Word n) M) :
    update (!δ) z (flip z η) (update δ z η h) = h := by
  by_cases hz : z = 0
  · subst z
    by_cases he : η 0 = δ <;> simp [update,he,act_twice]
  simp [update,hz]

private theorem update_square (z : Cursor n) (η : Tape n) (h : Box (Word n) M) :
    update false z (flip z η) (update false z η h) =
      if z = 0 then lamp M (remote η) h else h := by
  by_cases hz : z = 0
  · subst z
    cases he : η 0 <;> simp [update,he]
  simp [update,hz]

def T (n M : ℕ) : Level n M where
  toFun x := (x.1-1,x.2)
  invFun x := (x.1+1,x.2)
  left_inv x := by simp
  right_inv x := by simp

def W (n M : ℕ) : Level n M where
  toFun x := (x.1,flip x.1 x.2.1,update false x.1 x.2.1 x.2.2)
  invFun x := (x.1,flip x.1 x.2.1,update true x.1 x.2.1 x.2.2)
  left_inv x := by
    have hu := update_inverse false x.1 x.2.1 x.2.2
    simpa only [Bool.not_false,flip_twice,Prod.mk.eta] using
      congrArg (fun h ↦ (x.1,flip x.1 (flip x.1 x.2.1),h)) hu
  right_inv x := by
    have hu := update_inverse true x.1 x.2.1 x.2.2
    simpa only [Bool.not_true,flip_twice,Prod.mk.eta] using
      congrArg (fun h ↦ (x.1,flip x.1 (flip x.1 x.2.1),h)) hu

theorem T_apply (x : State n M) : T n M x = (x.1-1,x.2) := rfl
theorem W_apply (x : State n M) :
    W n M x = (x.1,flip x.1 x.2.1,update false x.1 x.2.1 x.2.2) := rfl

theorem T_nat (k : ℕ) (x : State n M) : (T n M ^ k) x = (x.1-k,x.2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih,T_apply]
    simp [sub_sub]

theorem T_int (i : ℤ) (x : State n M) : (T n M ^ i) x = (x.1-i,x.2) := by
  cases i with
  | ofNat k => simpa using T_nat k x
  | negSucc k =>
    rw [zpow_negSucc]
    apply (T n M ^ (k+1)).injective
    change (T n M ^ (k+1)) ((T n M ^ (k+1)).symm x) = _
    rw [Equiv.apply_symm_apply,T_nat]
    apply Prod.ext
    · simp; ring
    · rfl

theorem W_double (x : State n M) : (W n M ^ 2) x =
    (x.1,x.2.1,if x.1 = 0 then lamp M (remote x.2.1) x.2.2 else x.2.2) := by
  rw [sq,Equiv.Perm.mul_apply,W_apply,W_apply]
  simp only [flip_twice,update_square]

theorem W_four (n M : ℕ) : W n M ^ 4 = 1 := by
  apply Equiv.Perm.ext
  rintro ⟨z,η,h⟩
  rw [show (4:ℕ) = 2+2 from rfl, pow_add,Equiv.Perm.mul_apply,W_double,W_double]
  by_cases hz : z = 0 <;> simp [hz,act_twice]

theorem sw_apply (i : ℤ) (x : State n M) :
    (sw (T n M) (W n M) i) x =
      (x.1,flip (x.1+(i : Cursor n)) x.2.1,update false (x.1+(i : Cursor n)) x.2.1 x.2.2) := by
  simp only [sw,Equiv.Perm.mul_apply,T_int,W_apply,Int.cast_neg,sub_neg_eq_add,add_sub_cancel_right]

private theorem update_fixed {i j : ℤ} (z : Cursor n) (η : Tape n) (h : Box (Word n) M)
    (hne : i ≠ j) (hd : (j-i).natAbs < n) :
    update false (z+(i : Cursor n)) (flip (z+(j : Cursor n)) η) h = update false (z+(i : Cursor n)) η h := by
  by_cases hz : z+(i : Cursor n) = 0
  · have eq : z + j = ((j-i : ℤ) : Cursor n) := by
      rw [Int.cast_sub]
      calc
        _ = z+(i : Cursor n)+(j-i : Cursor n) := by ring
        _ = _ := by rw [hz,zero_add]
    have hn : (0 : Cursor n) ≠ z+(j : Cursor n) := by
      rw [←hz]
      exact fun he ↦ cast_distinct hne (by omega) (add_left_cancel he)
    have hr : remote (flip (z+(j : Cursor n)) η) = remote η := by
      apply remote_fixed
      intro k
      rw [eq]
      exact site_ne hd k
    simp only [update,hz,flip_else η hn,hr]
  rw [update_else _ hz,update_else _ hz]

private theorem updates_commute {i j : ℤ} (z : Cursor n) (η : Tape n) (h : Box (Word n) M)
    (hne : i ≠ j) (hd : (j-i).natAbs < n) :
    update false (z+(i : Cursor n)) (flip (z+(j : Cursor n)) η) (update false (z+(j : Cursor n)) η h) =
    update false (z+(j : Cursor n)) (flip (z+(i : Cursor n)) η) (update false (z+(i : Cursor n)) η h) := by
  rw [update_fixed z η _ hne hd,update_fixed z η _ hne.symm (by omega)]
  by_cases hz : z+(i : Cursor n) = 0
  · have hz' : z+(j : Cursor n) ≠ 0 := fun he ↦
      cast_distinct hne (by omega) (add_left_cancel (hz.trans he.symm))
    rw [update_else _ hz',update_else _ hz']
  rw [update_else _ hz,update_else _ hz]

theorem near_commute {i j : ℤ} (hd : (j-i).natAbs < n) :
    Commute (sw (T n M) (W n M) i) (sw (T n M) (W n M) j) := by
  by_cases he : i = j
  · rw [he]
  apply Equiv.Perm.ext
  intro x
  simp only [Equiv.Perm.mul_apply,sw_apply]
  rw [flip_commute,updates_commute _ _ _ he hd]

theorem commutes (M b : ℕ) (hn : 2*b < n) :
    commuteIn (T n M) (W n M) b :=
  fun _ _ _ _ ↦ near_commute (by omega)

end Device
end Contour
