import WSC.Charge

/-!
# Balancing the masses of two averages

At every step we add a choice on the lighter side. The leading trace
has a residual mass. We compare that residual with a hypothetical
later test value. The comparison is maintained simultaneously for
all bounded tests, even ones selected after seeing both traces.
-/
noncomputable section
namespace WSC

theorem interpolate {a u v w r B : ℝ} (hw : 0 ≤ w) (hr : w ≤ r)
    (hu : |a - r*u| ≤ B) (hv : |a - r*v| ≤ B) :
    |a - w*u - (r-w)*v| ≤ B := by
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  obtain ⟨hv₁,hv₂⟩ := abs_le.mp hv
  rw [abs_le]
  rcases le_total u v with h | h
  · constructor <;> linarith [mul_nonneg hw (sub_nonneg.mpr h),
      mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h)]
  · constructor <;> linarith [mul_nonneg hw (sub_nonneg.mpr h),
      mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h)]

def Lead (η : ℝ) (x y : Trace) (t : ℕ) : Prop :=
  mass y ≤ mass x ∧ ∀ f : ℕ → ℝ, (∀ j, |f j| ≤ 1) → ∀ z ≥ t,
    |score f x - score f y - (mass x - mass y) * f z| ≤
      mass x * η + 2 * (cost f η x z + cost f η y t)

variable {η : ℝ} {x y : Trace} {t i : ℕ} {w : ℚ≥0}

theorem lead_nil (η : ℝ) : Lead η [] [] 0 :=
  ⟨le_rfl,fun _ _ _ _ ↦ by simp [mass,cost,score]⟩

theorem Lead.tie (h : Lead η x y t) (he : mass x ≤ mass y) : Lead η y x t := by
  have hh := he.antisymm h.1
  refine ⟨he,?_⟩
  intro f hf z hz
  have hb := h.2 f hf t le_rfl
  rw [hh, sub_self, zero_mul, sub_zero,abs_sub_comm] at hb
  rw [hh, sub_self, zero_mul, sub_zero]
  linarith [(cost_mono f η y) hz]

theorem Lead.stay (h : Lead η x y t) (hi : t ≤ i)
    (hm : mass y + w ≤ mass x) : Lead η x ((i,w)::y) i := by
  refine ⟨hm,?_⟩
  intro f hf z hz
  let B := mass x * η + 2 * (cost f η x z + cost f η ((i,w)::y) i)
  have hy : cost f η y t ≤ cost f η ((i,w)::y) i :=
    (cost_mono f η y hi).trans (le_add_of_nonneg_right (debit_bounds _ _ _ _ _).1)
  have h₁ : |score f x - score f y - (mass x - mass y) * f i| ≤ B := by
    apply (h.2 f hf i hi).trans
    unfold B
    linarith [cost_mono f η x hz]
  have h₂ : |score f x - score f y - (mass x - mass y) * f z| ≤ B := by
    apply (h.2 f hf z (hi.trans hz)).trans
    unfold B
    linarith
  rw [score, mass, ← sub_sub, ← sub_sub]
  exact interpolate (NNRat.cast_nonneg w) (by linarith) h₁ h₂

theorem Lead.cross (h : Lead η x y t) (hη : 0 < η) (hi : t ≤ i)
    (hm : mass x ≤ mass y + w) : Lead η ((i,w)::y) x i := by
  refine ⟨hm,?_⟩
  intro f hf z hz
  have ha := h.2 f hf i hi
  have hb := scalar_debit (w := w) (r := mass y + (w : ℝ) - mass x)
    (by linarith) (by linarith [h.1]) hz hη hf
  have hh := cost_mono f η y hi
  rw [score, mass, cost, abs_le]
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  constructor <;> linarith

def Balanced (η : ℝ) (x y : Trace) (t : ℕ) : Prop := Lead η x y t ∨ Lead η y x t

theorem Balanced.symm (h : Balanced η x y t) : Balanced η y x t := Or.symm h

theorem Balanced.left (h : Balanced η x y t) (hm : mass y ≤ mass x) : Lead η x y t :=
  h.elim id fun g ↦ g.tie hm

theorem Balanced.move (h : Balanced η x y t) (hη : 0 < η)
    (hm : mass y ≤ mass x) (hi : t ≤ i) (w : ℚ≥0) : Balanced η x ((i,w)::y) i := by
  rcases le_total (mass y + (w : ℝ)) (mass x) with he|he
  · exact Or.inl ((h.left hm).stay hi he)
  · exact Or.inr ((h.left hm).cross hη hi he)

theorem Balanced.finish (h : Balanced η x y t) (hx : mass x = 1) (hy : mass y = 1)
    {f : ℕ → ℝ} (hf : ∀ j, |f j| ≤ 1) {e : ℝ}
    (hc : charge f η x ≤ e) (hd : charge f η y ≤ e) :
    |score f x - score f y| ≤ η + 4*e := by
  have hh := (h.left (hy.trans hx.symm).le).2 f hf t le_rfl
  rw [hx,hy,sub_self,zero_mul,sub_zero] at hh
  linarith [cost_le f η x t, cost_le f η y t]

end WSC
