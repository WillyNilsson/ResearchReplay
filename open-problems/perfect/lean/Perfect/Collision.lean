import Perfect.Base

open Set MeasureTheory Filter Topology
noncomputable section

namespace PerfectCopies

def scale {M : ℕ} (j : Fin M) : ℝ := 1 + (j.val:ℝ)/M

/-- Two tested phases coincide to one bin, up to multiples of the period. -/
def near (T h y : ℝ) : Prop := ∃ k : ℤ, k*T-h ≤ y ∧ y ≤ k*T+h

theorem near_neg {T h y : ℝ} (hy : near T h y) : near T h (-y) := by
  obtain ⟨k,hk,hk'⟩ := hy
  refine ⟨-k, ?_⟩
  push_cast
  constructor <;> linarith

private theorem separated {T h x y : ℝ} (hT : 0 ≤ T)
    (hx : near T h x) (hy : near T h y) (lo : 2*h < x-y) (hi : x-y < T-2*h) :
    False := by
  obtain ⟨k,hk,hk'⟩ := hx
  obtain ⟨l,hl,hl'⟩ := hy
  rcases le_or_gt k l with h|h
  · have hm := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ l by exact_mod_cast h) hT
    linarith
  · have hlk : (l : ℝ) + 1 ≤ k := by exact_mod_cast (show l+1 ≤ k by omega)
    have hm := mul_le_mul_of_nonneg_right hlk hT
    linarith

private theorem stride {h ν : ℝ} (hν : 0 < ν) (hν' : ν ≤ h) :
    ∃ d : ℕ, 4*h ≤ d*ν ∧ d*ν ≤ 5*h := by
  have hh := hν.trans_le hν'
  use ⌈4*h/ν⌉₊
  refine ⟨(div_le_iff₀ hν).mp (Nat.le_ceil _), ?_⟩
  have hu := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
    (by positivity : 0 ≤ 4*h/ν)) hν
  rw [add_mul, div_mul_cancel₀ _ hν.ne', one_mul] at hu
  linarith

private theorem offset_distinct {M L d : ℕ} {a ν h T : ℝ}
    (hν : 0 < ν) (hd : 4*h ≤ d*ν) (hd' : d*ν ≤ 5*h)
    (hL : (L:ℝ) * (12*h) ≤ T) (hh : 0 < h)
    {i j : Fin M} {u v : Fin L}
    (hi : near T h (a + i.val*ν)) (hj : near T h (a + j.val*ν))
    (he : i.val + u.val*d = j.val + v.val*d) (hu : u < v) : False := by
  have h₁ : (u.val:ℝ)+1 ≤ v.val := by exact_mod_cast (show u.val+1 ≤ v.val from hu)
  have h₂ : (v.val:ℝ)+1 ≤ L := by exact_mod_cast (show v.val+1 ≤ L from v.isLt)
  have h₃ : (i.val:ℝ) + u.val*d = j.val + (v.val:ℝ)*d := by exact_mod_cast he
  have hu₀ : 0 ≤ (u.val:ℝ) := by positivity
  have hd₀ := mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hν.le
  have he' := congrArg (fun z : ℝ => z*ν) h₃
  have h₄ := mul_le_mul_of_nonneg_right h₁ hd₀
  have h₅ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 12*h by positivity)
  have h₆ := mul_le_mul_of_nonneg_left (show d*ν ≤ 12*h by linarith) (Nat.cast_nonneg v.val)
  have h₇ := mul_nonneg hu₀ hd₀
  refine separated (le_trans (by positivity) hL) hi hj ?_ ?_
  · linarith only [he',h₄,hd,hh]
  · linarith only [he',h₅,h₆,h₇,hh,hL]

private theorem pack {M L : ℕ} {a ν h T : ℝ}
    (hν : 0 < ν) (hν' : ν ≤ h)
    (hL : (L:ℝ) * (12*h) ≤ T) (hM : T ≤ M*ν)
    (S : Finset (Fin M)) (hs : ∀ i ∈ S, near T h (a + i.val*ν)) :
    S.card * L ≤ 2*M := by
  obtain ⟨d,hd,hd'⟩ := stride hν hν'
  have hh := hν.trans_le hν'
  have hbound : L*d ≤ M := by
    have hu := mul_le_mul_of_nonneg_left (show (d:ℝ)*ν ≤ 12*h by linarith)
      (Nat.cast_nonneg (α := ℝ) L)
    rw [← mul_assoc] at hu
    exact_mod_cast (le_of_mul_le_mul_right ((hu.trans hL).trans hM) hν)
  let f (z : S × Fin L) : Fin (2*M) := ⟨z.1.val.val + z.2.val*d, by
    have h := (Nat.mul_le_mul_right d z.2.isLt.le).trans hbound
    omega⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨i,hi⟩,u⟩ ⟨⟨j,hj⟩,v⟩ he
    have he' : i.val + u.val*d = j.val + v.val*d := congrArg Fin.val he
    rcases lt_trichotomy u v with h|h|h
    · exact False.elim (offset_distinct hν hd hd' hL hh (hs i hi) (hs j hj) he' h)
    · subst v
      have hij : i = j := Fin.ext (by omega)
      subst j
      rfl
    · exact False.elim (offset_distinct hν hd hd' hL hh (hs j hj) (hs i hi) he'.symm h)
  simpa using Fintype.card_le_of_injective f hf

theorem collisions {M n L : ℕ} (hM : 0 < M) {a : Fin n → ℝ}
    (ha : Function.Injective a) {h T : ℝ} (hL : (L:ℝ) * (12*h) ≤ T)
    (hl : ∀ i j, i ≠ j → T ≤ |a i - a j|)
    (hu : ∀ i j, |a i - a j|/M ≤ h) :
    ∃ U : Finset (Fin M), U.card * L ≤ n*n*(2*M) ∧
      ∀ j ∉ U, ∀ i k, i ≠ k → ¬ near T h (scale j * (a i - a k)) := by
  classical
  let w (b : Fin n × Fin n) : Finset (Fin M) := Finset.univ.filter
    (fun j ↦ b.1 ≠ b.2 ∧ near T h (scale j * |a b.1 - a b.2|))
  have hw : ∀ b, (w b).card * L ≤ 2*M := by
    rintro ⟨i,k⟩
    by_cases hne : i = k
    · simp [w,hne]
    have hΔ : 0 < |a i-a k| := abs_pos.mpr (sub_ne_zero.mpr (ha.ne hne))
    have hM' : 0 < (M:ℝ) := by positivity
    have hu' := hu i k
    refine pack (a := |a i-a k|) (div_pos hΔ hM') hu' hL ?_ _ ?_
    · rw [mul_div_cancel₀ _ hM'.ne']; exact hl i k hne
    · intro j hj
      have hh := (Finset.mem_filter.mp hj).2.2
      have he : |a i-a k| + j.val*(|a i-a k|/M) =
         scale j * |a i-a k| := by unfold scale; ring
      rw [he]
      exact hh
  refine ⟨Finset.univ.biUnion w, ?_, ?_⟩
  · refine (Nat.mul_le_mul_right L Finset.card_biUnion_le).trans ?_
    rw [Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum (fun b _ ↦ hw b)) ?_
    simp
  · intro j hj i k hne hc
    apply hj
    refine Finset.mem_biUnion.mpr ⟨(i,k),Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hne, ?_⟩⟩
    change near T h (scale j * |a i - a k|)
    rcases le_or_gt 0 (a i-a k) with hh|hh
    · rwa [abs_of_nonneg hh]
    · rw [abs_of_neg hh,mul_neg]
      exact near_neg hc

end PerfectCopies
