import Perfect.Collision
import Perfect.Greedy

open Set MeasureTheory Filter Topology
noncomputable section

namespace PerfectCopies

/-- Bins of length h in a period of length K h. -/
def inBin {K : ℕ} (h : ℝ) (b : Fin K) (y : ℝ) : Prop :=
  ∃ z : ℤ, z*(K*h)+b.val*h ≤ y ∧ y < z*(K*h)+b.val*h+h

theorem has_bin {K : ℕ} (hK : 0 < K) {h : ℝ} (hh : 0 < h) (y : ℝ) :
    ∃ b : Fin K, inBin h b y := by
  let k := ⌊y/h⌋
  have hK' : (0 : ℤ) < K := by positivity
  have hlo := Int.emod_nonneg k hK'.ne'
  have hhi := Int.emod_lt_of_pos k hK'
  let b : Fin K := ⟨(k%K).toNat, by omega⟩
  have he : (b.val : ℤ) + K*(k/K) = k := by
    change ((k%K).toNat:ℤ)+_ = k
    rw [Int.toNat_of_nonneg hlo, Int.emod_add_mul_ediv]
  have he' : (b.val:ℝ) + K*((k/K:ℤ):ℝ) = k := by exact_mod_cast he
  have hl : (k : ℝ)*h ≤ y := (le_div_iff₀ hh).mp (Int.floor_le _)
  have hu : y < ((k : ℝ)+1)*h := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one _)
  refine ⟨b,k/K,?_⟩
  constructor <;> linarith only [hl,hu,congrArg (fun z : ℝ => z*h) he']

theorem inBin_near {K : ℕ} {h : ℝ} {b : Fin K} {y z : ℝ}
    (hy : inBin h b y) (hz : inBin h b z) : near (K*h) h (y-z) := by
  obtain ⟨k,hk,hk'⟩ := hy
  obtain ⟨l,hl,hl'⟩ := hz
  refine ⟨k-l,?_⟩
  push_cast
  constructor <;> linarith

def binHole {K : ℕ} (h r : ℝ) (b : Fin K) := wave (K*h) (b.val*h-2*h+r) (6*h)

theorem binHole_hit {K M : ℕ} {h x r a t : ℝ} {b ℓ : Fin K} {j : Fin M}
    (hx : inBin h ℓ (x-r))
    (hbin : inBin h b (ℓ.val*h + scale j*a))
    (ha : |a|/M ≤ h) (ht : t ∈ Icc (scale j) (scale j+1/M)) :
    x + t*a ∈ binHole h r b := by
  obtain ⟨k,hk,hk'⟩ := hx
  obtain ⟨l,hl,hl'⟩ := hbin
  have h₀ : |(t-scale j)*a| ≤ h := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    calc
      _ ≤ 1/(M:ℝ)*|a| := mul_le_mul_of_nonneg_right (by linarith [ht.2]) (abs_nonneg _)
      _ = |a|/M := by ring
      _ ≤ h := ha
  have h₁ := abs_le.mp h₀
  refine ⟨k+l, ?_⟩
  push_cast
  constructor <;> linarith only [hk,hk',hl,hl',h₁.1,h₁.2]

def holes {K : ℕ} (h r : ℝ) (B : Finset (Fin K)) : Set ℝ :=
  ⋃ b ∈ B, binHole h r b

theorem holes_open {K : ℕ} (h r : ℝ) (B : Finset (Fin K)) :
    IsOpen (holes h r B) := by
  exact isOpen_iUnion (fun _ ↦ isOpen_iUnion fun _ ↦ wave_open _ _ _)

theorem holes_cost {K N : ℕ} (hN : 0 < N) (hK : K = 12*N^6) {h : ℝ} (hh : 0 < h)
    (B : Finset (Fin K)) (hB : B.card ≤ 96*N^5)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ∃ r, μ.real (holes h r B) ≤ 96/N * μ.real univ := by
  have hw : (N^6:ℕ)*(6*h) ≤ K*h := by
    have hu : N^6*6 ≤ K := by omega
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu) hh.le
  let s (j : Fin (N^6)) := j.val*(6*h)
  have he : ∑ j : Fin (N^6), μ.real (holes h (s j) B) ≤ (B.card:ℝ)*μ.real univ := by
    calc
      _ ≤ ∑ j, ∑ b ∈ B, μ.real (binHole h (s j) b) :=
        Finset.sum_le_sum (fun j _ ↦ measureReal_biUnion_finset_le _ _)
      _ = ∑ b ∈ B, ∑ j, μ.real (binHole h (s j) b) := Finset.sum_comm
      _ ≤ ∑ _b ∈ B, μ.real univ :=
        Finset.sum_le_sum fun b _ ↦ wave_sum μ (a := b.val*h-2*h) (by positivity) hw
      _ = _ := by simp [nsmul_eq_mul]
  obtain ⟨j,hj⟩ := fin_mean (by positivity : 0 < N^6) he
  use s j
  have hb : (B.card:ℝ) ≤ 96*(N:ℝ)^5 := by exact_mod_cast hB
  refine hj.trans ?_
  calc
    _ ≤ 96*N^5*μ.real univ/((N^6:ℕ):ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb measureReal_nonneg)
          (by positivity)
    _ = _ := by push_cast; field_simp

theorem bin_cover {K N M : ℕ} (hN : 0 < N) (hK : K = 12*N^6) {h : ℝ} (hh : 0 < h)
    {P : Set ℝ} {a : Fin (N^2) → ℝ} (ha : ∀ i, a i ∈ P)
    (hu : ∀ i, |a i|/M ≤ h) (U : Finset (Fin M))
    (hU : ∀ j ∉ U, ∀ i k, i ≠ k → ¬ near (K*h) h (scale j * (a i - a k))) :
    ∃ B : Finset (Fin K), ∃ V : Finset (Fin M), B.card ≤ 96*N^5 ∧
      (V.card:ℝ) ≤ 12*M/(N:ℝ)^2 ∧
      ∀ j ∉ U, j ∉ V → ∀ r, covers P (holes h r B) (scale j) (1/M) := by
  have hK' : 0 < K := by rw [hK]; positivity
  choose bin hb using has_bin hK' hh
  let S := Finset.univ.filter (fun p : Fin M × Fin K ↦ p.1 ∉ U)
  let g (p : Fin M × Fin K) (i : Fin (N^2)) := bin (p.2.val*h + scale p.1*a i)
  let f (p : Fin M × Fin K) := Finset.univ.image (g p)
  have hf : ∀ p ∈ S, (f p).card = N^2 := by
    intro p hp
    have hg : Function.Injective (g p) := by
      intro i k he
      by_contra hne
      apply hU p.1 (Finset.mem_filter.mp hp).2 i k hne
      have hi : inBin h (g p i) (p.2.val*h + scale p.1*a i) := hb _
      have hk : inBin h (g p k) (p.2.val*h + scale p.1*a k) := hb _
      rw [he] at hi
      have h := inBin_near hi hk
      rwa [add_sub_add_left_eq_sub, ← mul_sub] at h
    simpa [f] using Finset.card_image_of_injective Finset.univ hg
  have hn : N^2 ≤ K := hK.symm ▸ num_bins hN
  obtain ⟨B,W,hB,hW,hg⟩ := greedy hK' hn S f hf (96*N^5)
  refine ⟨B,W.image Prod.fst,hB,?_,?_⟩
  · have hs : S.card ≤ M*K := by simpa using Finset.card_le_univ S
    refine le_trans ?_ (hW.trans (greedy_bound hN hK rfl hs))
    exact_mod_cast (Finset.card_image_le : (W.image Prod.fst).card ≤ W.card)
  · intro j hj hv r t ht x
    let ℓ := bin (x-r)
    have hw : (j,ℓ) ∉ W := fun hw ↦ hv (Finset.mem_image_of_mem Prod.fst hw)
    obtain ⟨b,hb',hib⟩ := hg (j,ℓ) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩) hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hib
    refine ⟨a i, ha i, mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨hb',?_⟩⟩⟩
    exact binHole_hit (hx := hb (x-r)) (hb _) (hu i) ht

end PerfectCopies
