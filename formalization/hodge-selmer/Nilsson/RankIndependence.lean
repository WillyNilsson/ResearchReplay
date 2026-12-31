module

public import Nilsson.RankTests

/-! The finite ranks fix the defect over different coefficient fields.
Only the dimensions and the two intersection rank sequences must agree. -/
@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle

open scoped Classical

variable {F K : Type*} [Field F] [CharZero F] [Field K] [CharZero K]
    {p q D G : ℕ → ℕ} {a s s' v w : ℕ}

theorem identify (hp : p 0 = 1) (hw : v < w)
    (lo : Section F p v s D a) (hi : Section F p w s G a) {t : ℕ}
    (ht : IsLeast {j : ℕ | 1 ≤ j ∧ G j ≠ D j} t) :
    s = a*(t-1)-v := by
  obtain ⟨_,hv,hs,_⟩ := lo.series
  have H := (finite hp hw (B := s = 0) Iff.rfl lo hi).1
  rw [ht.unique H,Nat.add_sub_cancel,Nat.mul_div_cancel' (dvd_add hv hs),Nat.add_sub_cancel_left]

theorem independence (hp : p 0 = 1) (hq : q 0 = 1) (hw : v < w)
    (lo : Section F p v s D a) (hi : Section F p w s G a)
    (lo' : Section K q v s' D a) (hi' : Section K q w s' G a) :
    s = s' := by
  have ht := (finite hp hw (B := s = 0) Iff.rfl lo hi).1
  exact (identify hp hw lo hi ht).trans (identify hq hw lo' hi' ht).symm

end Nilsson.FiniteCycle
