import Layers.Alternation
import Layers.Rows

/-!
# Property Q with constant one

All maps are extended to the set of all finite words. The hypotheses and
conclusions only test their values on strictly increasing d-tuples.
-/
noncomputable section
open Set Filter
namespace Layers

def HasQ (X : Type) [MetricSpace X] (C : ℝ) : Prop :=
  ∀ (d : ℕ) (f : Word → X) (L : ℝ), 0 ≤ L →
    (∀ x y, Edge d x y → dist (f x) (f y) ≤ L) →
      ∃ K : Set ℕ, K.Infinite ∧ ∀ x y, From K d x → From K d y → dist (f x) (f y) ≤ C * L

def Close (f : Word → Vertex) (d L : ℕ) : Prop :=
  ∀ᶠ p : Pair in alt (2*d), Fits (f p.1).val (f p.2).val L

variable {f : Word → Vertex} {d L k p : ℕ}

theorem escapes {g : Word → ℕ} (h : ¬∃ k, ∀ᶠ w in tuples d, g w = k) (t : ℕ) :
    ∀ᶠ w in tuples d, t < g w := by
  have hn : ¬∀ᶠ w in tuples d, g w ∈ Set.Iic t := fun ht ↦ h (eventually_fixed (finite_Iic t) ht)
  exact (Ultrafilter.eventually_not.mpr hn).mono (fun w hw ↦ lt_of_not_ge hw)

theorem one_level (h : Close f d L) : ∃ k, ∀ᶠ w in tuples d, (f w).val.length = k := by
  by_contra hn
  have hl := escapes hn L
  apply hn
  apply fixed_of_equal (fun w ↦ (f w).val.length)
  filter_upwards [h, alt_left.mpr hl] with u hu he
  by_contra hne
  have := hu.diff hne
  omega

def entries (f : Word → Vertex) (i : ℕ) (w : Word) : Word := row (f w).val i

def Fixed (f : Word → Vertex) (d i : ℕ) : Prop :=
  ∃ a, ∀ᶠ w in tuples d, entries f i w = a

theorem varying {i : ℕ} (hi : i < k) (hk : ∀ᶠ w in tuples d, (f w).val.length = k)
    (hn : ¬Fixed f d i) (L : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ᶠ u : Pair in alt (2*d),
      ¬Good L t (entries f i u.1) (entries f i u.2) := by
  have heq : ∀ᶠ p : Pair in alt (2*d), entries f i p.1 ≠ entries f i p.2 :=
    Ultrafilter.eventually_not.mpr (fun h ↦ hn (fixed_of_equal _ h))
  by_cases hl : ∃ n, ∀ᶠ w in tuples d, (entries f i w).length = n
  · obtain ⟨n,h⟩ := hl
    filter_upwards [eventually_ge_atTop n] with t ht
    have hu : ∀ᶠ w in tuples d, ¬Small t (entries f i w) :=
      Ultrafilter.eventually_not.mpr fun hs ↦
        hn (eventually_fixed (f := entries f i) (finite_words t t) hs)
    filter_upwards [heq,alt_left.mpr h,alt_left.mpr hu] with p hp hp' hps
    rintro (he | ⟨hs,_⟩ | ⟨ha,_⟩)
    · exact hp he
    · exact hps hs
    · omega
  · have he (s : ℕ) : ∀ᶠ w in tuples d, s < (entries f i w).length := escapes hl s
    filter_upwards [eventually_gt_atTop (2*d*L)] with t ht
    let F : Word → ℕ → ℕ := fun w ↦ token (f w).val i t
    have hz (s : ℕ) : ∀ᶠ w in tuples d, F w s ≤ 0 := by
      filter_upwards [hk, he s] with w hw hws
      exact (token_zero (t := t) (f w).property (by omega) hws).le
    apply Ultrafilter.eventually_not.mpr
    intro hg
    have hb : ∀ᶠ u : Pair in alt (2*d), ∀ s,
        F u.1 s ≤ F u.2 s + L ∧ F u.2 s ≤ F u.1 s + L := by
      filter_upwards [hg, heq, alt_left.mpr (he t)] with u hu hh hl'
      rcases hu with he | ⟨hs,_⟩ | ⟨_,_,hh'⟩
      · exact (hh he).elim
      · exact (hl'.not_ge hs.1).elim
      · exact hh'
    obtain ⟨w, hw, hwt⟩ := ((uniform_bound F hz hb).and (he t)).exists
    obtain ⟨s,hs⟩ := token_ends (f w).val i t hwt.le
    have hle : token (f w).val i t s ≤ 0 + 2*d*L := hw s
    rw [hs] at hle
    omega

/-- All but at most L rows are fixed on a common large set. -/
theorem rigidity (h : Close f d L) (hk : ∀ᶠ w in tuples d, (f w).val.length = k) :
    ∃ E : Finset ℕ, E.card ≤ L ∧ ∀ i < k, i ∉ E → Fixed f d i := by
  have hh : ∀ᶠ t : ℕ in atTop, ∀ i ∈ Set.Iio k, ∀ᶠ p : Pair in alt (2*d),
      Good L t (entries f i p.1) (entries f i p.2) → Fixed f d i := by
    refine (eventually_all_finite (finite_Iio k)).mpr fun i hi ↦ ?_
    by_cases hf : Fixed f d i
    · exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ _ ↦ hf
    exact (varying hi hk hf L).mono fun _ he ↦ he.mono fun _ hn hh ↦ (hn hh).elim
  obtain ⟨t,ht⟩ := hh.exists
  have hu := (eventually_all_finite (finite_Iio k)).mpr ht
  obtain ⟨p,hp,hx,hy,hg⟩ := (h.and ((alt_left.mpr hk).and ((alt_right.mpr hk).and hu))).exists
  obtain ⟨E,hE,he⟩ := hp.rows (hx.trans hy.symm) t
  exact ⟨E,hE,fun i hi hn ↦ hg i hi (he i (hi.trans_eq hx.symm) hn)⟩

theorem concentrate (h : Close f d L) :
    ∃ K : Set ℕ, K.Infinite ∧ ∀ x y, From K d x → From K d y →
      gap (f x).val (f y).val ≤ L := by
  by_cases hL : L = 0
  · obtain ⟨a,ha⟩ := fixed_of_equal (d := d) f (h.mono fun _ he ↦ Subtype.ext (he.zero hL))
    obtain ⟨K,hi,hk⟩ := fusion ha
    exact ⟨K,hi,fun x y hx hy ↦ by simp [hk x hx,hk y hy]⟩
  obtain ⟨k, hk⟩ := one_level h
  obtain ⟨E,hE,he⟩ := rigidity h hk
  have H (i : ℕ) : ∃ v, ∀ᶠ w in tuples d, i < k → i ∉ E → entries f i w = v := by
    by_cases hi : i < k ∧ i ∉ E
    · obtain ⟨a,ha⟩ := he i hi.1 hi.2
      exact ⟨a,ha.mono fun _ hw _ _ ↦ hw⟩
    exact ⟨[],Eventually.of_forall fun _ hh hn ↦ (hi ⟨hh,hn⟩).elim⟩
  choose v hv using H
  have ha : ∀ᶠ w in tuples d, ∀ i ∈ Set.Iio k, i ∉ E → entries f i w = v i :=
    (eventually_all_finite (finite_Iio k)).mpr fun i hi ↦ (hv i).mono fun _ hh ↦ hh hi
  obtain ⟨K, hi, hh⟩ := fusion (hk.and ha)
  refine ⟨K, hi, fun x y hx hy ↦ ?_⟩
  obtain ⟨hxk,hxa⟩ := hh x hx
  obtain ⟨hyk,hya⟩ := hh y hy
  refine gap_le.mpr ⟨fun hz ↦ (hL hz).elim,by simp [hxk,hyk],fun _ _ ↦ ⟨E,hE,?_⟩⟩
  intro i hi hn
  have hi' := hi.trans_eq hxk
  exact Or.inl ((hxa i hi' hn).trans (hya i hi' hn).symm)

theorem propertyQ : HasQ Vertex 1 := by
  intro d f L hL he
  have h : Close f d ⌊L⌋₊ := by
    filter_upwards [alt_edge d] with u hu
    exact gap_le.mp (Nat.le_floor (he u.1 u.2 hu))
  obtain ⟨K,hK,hh⟩ := concentrate h
  refine ⟨K,hK, fun x y hx hy ↦ ?_⟩
  rw [dist_eq,one_mul]
  exact (Nat.cast_le.mpr (hh x y hx hy)).trans (Nat.floor_le hL)

end Layers

