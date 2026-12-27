import Bidual.RealTests

/-!
# Encoding increasingly fine thresholds in separate bands
-/
noncomputable section
namespace Bidual.Exact

def band (k m : ℕ) := Nat.pair (4*k+4) m
def index (M : ℕ) := (Nat.unpair M).2
def onBand (k M : ℕ) : Prop := (Nat.unpair M).1 = 4*k+4
instance (k M : ℕ) : Decidable (onBand k M) := inferInstanceAs (Decidable (_ = _ : Prop))

@[simp] lemma index_band (k m : ℕ) : index (band k m) = m := by
  simp [index,band,Nat.unpair_pair]

@[simp] lemma on_band (k j m : ℕ) : onBand k (band j m) ↔ j = k := by
  simp only [onBand,band,Nat.unpair_pair]
  omega

lemma of_band {k M : ℕ} (h : onBand k M) : band k (index M) = M := by
  unfold onBand at h
  unfold band index
  rw [← h,Nat.pair_unpair]

lemma band_radius {k M : ℕ} (h : onBand k M) :
    16 * radius k ^ 4 * radius (index M) ≤ radius M := by
  have he : 4*k+4+index M ≤ M := (Nat.add_le_pair _ _).trans_eq (of_band h)
  apply le_trans _ (radius_mono he)
  unfold radius
  rw [pow_add,pow_add,pow_mul' (2:ℝ) 4 k]
  exact le_of_eq (by ring)

def mesh (k r : ℕ) : ℝ := r / radius k ^ 4
def parent (r : ℕ) := 16 * (r / 16)

lemma mesh_nn (k r : ℕ) : 0 ≤ mesh k r :=
  div_nonneg (Nat.cast_nonneg _) (pow_nonneg (radius_pos _).le _)

lemma mesh_step (k r : ℕ) : mesh (k+1) (parent r) = mesh k (r/16) := by
  unfold mesh radius parent
  push_cast
  rw [pow_succ]
  field_simp
  ring

lemma mesh_gap (k r : ℕ) : |mesh k r - mesh k (parent r)| ≤ 16 / radius k ^ 4 := by
  have h0 := Nat.div_add_mod r 16
  have h1 := Nat.mod_lt r (by norm_num : 0 < 16)
  have hlo : (parent r : ℝ) ≤ r := by exact_mod_cast (show parent r ≤ r by unfold parent; omega)
  have hhi : (r:ℝ) ≤ (parent r:ℝ) + 16 := by
    exact_mod_cast (show r ≤ parent r + 16 by unfold parent; omega)
  have hp := pow_pos (radius_pos k) 4
  unfold mesh
  rw [← sub_div,abs_div,abs_of_pos hp,abs_of_nonneg (by linarith : 0 ≤ (r:ℝ) - parent r)]
  exact div_le_div_of_nonneg_right (by linarith) hp.le

def aim (p : Site) : Aim := ⟨index p.1.m, p.1.i, p.1.pos, time p.1.m p.2⟩

def prev (x : X) (δ : ℝ) (k : ℕ) (p : Site) : ℝ :=
  if k = 0 then 0 else raw x δ (aim p) (mesh k (parent p.1.r))

def part (k : ℕ) (x : X) (δ : ℝ) : Field := fun p =>
  if onBand k p.1.m then
    radius k * (raw x δ (aim p) (mesh k p.1.r) - prev x δ k p)
  else 0

variable {x : X} {δ : ℝ} {p : Site} {k : ℕ}

lemma part_zero (k : ℕ) (hd : 0 ≤ δ) : part k 0 δ = 0 := by
  funext p
  simp [part,prev,raw_zero hd (mesh_nn _ _)]

lemma active_part (h : part k x δ p ≠ 0) : onBand k p.1.m ∧
    ∃ r : ℕ, (r = p.1.r ∨ r = parent p.1.r) ∧ 0 < raw x δ (aim p) (mesh k r) := by
  by_cases hh : onBand k p.1.m
  · refine ⟨hh,?_⟩
    by_cases hn : 0 < raw x δ (aim p) (mesh k p.1.r)
    · exact ⟨_,.inl rfl,hn⟩
    · have he := le_antisymm (not_lt.mp hn) (nonneg _ _ _ _)
      refine ⟨_,.inr rfl,?_⟩
      by_contra! h'
      have hi := le_antisymm h' (nonneg _ _ _ _)
      simp [part,prev,he,hi] at h
  · simp [part,hh] at h

lemma active_window (hd : 0 ≤ δ) (h : part k x δ p ≠ 0) :
    onBand k p.1.m ∧ 0 < window x (index p.1.m) := by
  obtain ⟨hu,r,_,hr⟩ := active_part h
  exact ⟨hu,(visible hd (mesh_nn _ r) hr).2.2⟩

lemma digit_bound {k M r : ℕ} (h : onBand k M) (hq : mesh k r < 4 * radius (index M)) :
    r + 16 ≤ delay M := by
  have hp := radius_pos k
  have hh := (div_lt_iff₀ (pow_pos hp 4)).mp hq
  have hl : 1 ≤ radius k ^ 4 * radius (index M) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_radius k)) (one_radius _)
  have hr : (r:ℝ) + 16 ≤ delay M := by
    linarith [band_radius h,delay_real M]
  exact_mod_cast hr

lemma part_valid (k : ℕ) (x : X) (hd : 0 ≤ δ) : Valid (part k x δ) := by
  intro p h
  by_contra hn
  obtain ⟨hu,r,hq,hr⟩ := active_part hn
  obtain ⟨hi,hb,_⟩ := visible hd (mesh_nn k r) hr
  have hh := digit_bound hu (show mesh k r < 4 * radius (index p.1.m) from hb)
  have hs := delay_le p.1.m
  have he : p.1.r ≤ delay p.1.m := by
    rcases hq with rfl|rfl
    · omega
    · have ht := Nat.div_add_mod p.1.r 16
      have ht' := Nat.mod_lt p.1.r (by norm_num : 0 < 16)
      unfold parent at hh
      omega
  change p.1.i < time p.1.m p.2 at hi
  unfold time at hi
  exact h ⟨by omega,by omega,by omega⟩

lemma part_ends (k : ℕ) (x : X) (hd : 0 < δ) : ∃ n, Ends (part k x δ) n := by
  obtain ⟨l,hl⟩ := vanishes x hd
  obtain ⟨S,_,hs⟩ := few_windows x
  refine ⟨l + (S.image (band k)).sup delay,?_⟩
  intro p hp
  by_contra he
  obtain ⟨hu,r,_,hr⟩ := active_part he
  have hm : p.1.m ∈ S.image (band k) :=
    Finset.mem_image.mpr ⟨_,hs _ (active_window hd.le he).2,of_band hu⟩
  have hle := Finset.le_sup (f := delay) hm
  have ht : δ < tau x (time p.1.m p.2 - 1) := (seen hr).2.1
  have hl' : l ≤ time p.1.m p.2 - 1 := by unfold time; omega
  exact (not_le.mpr ht) (tau_le fun i hi => (hl i (hl'.trans hi)).le)

end Bidual.Exact

