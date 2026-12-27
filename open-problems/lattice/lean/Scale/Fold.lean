import Scale.Basic

/-! A coordinate folds onto [0,T]. The low and high bands use the
    even and odd multiples of T, respectively, as centers. -/

namespace Scale
variable {T L k : ℕ}

def fold (T : ℕ) (x : ℤ) : ℕ :=
  let s := (x % ((2*T:ℕ) : ℤ)).toNat
  min s (2*T - s)

def center (T : ℕ) (b : Bool) (x : ℤ) : ℤ :=
  let m := ((2*T:ℕ) : ℤ)
  if b then (if x % m ≤ T then m*(x/m) else m*(x/m+1))
  else m*(x/m) + T

@[simp] theorem fold_period (x z : ℤ) (T : ℕ) :
    fold T (x+((2*T:ℕ):ℤ)*z) = fold T x := by
  simp only [fold, Int.add_mul_emod_self_left]

theorem center_form (T : ℕ) (b : Bool) (x : ℤ) :
    ∃ z : ℤ, center T b x = ((2*T:ℕ) : ℤ)*z + (if b then 0 else (T:ℤ)) := by
  cases b
  · exact ⟨_,rfl⟩
  simp only [center, if_true, add_zero]
  split <;> exact ⟨_,rfl⟩

theorem centers_apart (T : ℕ) (b : Bool) (x y : ℤ)
    (hne : center T b x ≠ center T b y) :
    2*T ≤ (center T b x - center T b y).natAbs := by
  obtain ⟨u,hu⟩ := center_form T b x
  obtain ⟨v,hv⟩ := center_form T b y
  have huv : u-v ≠ 0 := by
    intro h
    apply hne
    rw [hu,hv,sub_eq_zero.mp h]
  rw [hu,hv,add_sub_add_right_eq_sub, ← mul_sub, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr huv)

theorem fold_info (hT : 0 < T) (x : ℤ) :
    fold T x ≤ T ∧ (x-center T true x).natAbs = fold T x ∧
    (x-center T false x).natAbs + fold T x = T := by
  let m := ((2*T:ℕ) : ℤ)
  have hm : 0 < m := by unfold m; omega
  have hm' : m = (2*T:ℕ) := rfl
  have a := Int.emod_nonneg x hm.ne'
  have b := Int.emod_lt_of_pos x hm
  have c := Int.emod_add_mul_ediv x m
  have e : m*(x/m+1) = m*(x/m)+m := by ring
  have g : x - m*(x/m) = x%m := by omega
  simp only [center, fold, if_true, Bool.false_eq_true, if_false]
  unfold m at *
  split <;> simp only [e, ← sub_sub, g] <;> omega

theorem fold_bound (hT : 0 < T) (x y : ℤ) :
    fold T x ≤ (x-y).natAbs + fold T y := by
  obtain ⟨a,b,_⟩ := fold_info hT x
  obtain ⟨_,c,_⟩ := fold_info hT y
  by_cases h : center T true x = center T true y
  · omega
  have := centers_apart T true x y h
  omega

theorem same_center {x y : ℤ} {b : Bool} (hd : (x-y).natAbs ≤ L)
    (hx : (x-center T b x).natAbs + L ≤ T)
    (hy : (y-center T b y).natAbs + L ≤ T)
    (hL : 0 < L) : center T b x = center T b y := by
  by_contra h
  have := centers_apart T b x y h
  omega

end Scale
