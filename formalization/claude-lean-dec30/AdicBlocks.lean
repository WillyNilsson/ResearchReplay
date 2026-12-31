import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# AdicBlocks: the coefficient calculation of the persistent-cokernel example

Sheaf-free model of §8 of the manuscript.

* Coordinates are multi-indices `α : Fin n → ℕ` with total degree `deg α`.
* A coefficient lies in `M` (standing for `K[[u,v]]`). The subset `I ⊆ M` with
  `0 ∈ I` stands for the ideal `(u,v)`. An element `m ∉ I` stands for `1`.
* `Sec I r b` is the order-`b` section space. A section `x` vanishes for `deg α ≥ b`.
  The coefficient `x α` must lie in `I` whenever `deg α + r < b`, so the free top data
  sits in degrees with `deg α + r ≥ b`. This coefficientwise condition is taken as the
  hypothesis-level description of the domain. It replaces the local-cohomology argument
  that `t₁^r/(uv)` can be split precisely on `(u,v)`, which is not formalized here.
* `trunc a` is the reduction from order `b` to order `a`.

Proved results:
1. An exact description of the image of `trunc a` on `Sec I r b` for `a ≤ b`, via
   extension by zero.
2. Stabilization from `b = a + r` on, and failure for `a ≤ b < a + r` when there is at
   least one variable (`n = s+1`). The delay `r` is therefore sharp.
3. An exact criterion for lifting from order `b-1` to order `b` (top layer in `I`), and
   non-surjectivity of every step `b → b-1` (in particular `r = 1`, `b ≥ 2`).
4. The number of degree-`i` monomials in `n ≥ 1` variables is
   `Nat.choose (i+n-1) (n-1)`, and such a finite set exists.
-/

namespace AdicBlocks

variable {M : Type*} [Zero M]

/-- Total degree of a multi-index. -/
def deg {n : ℕ} (α : Fin n → ℕ) : ℕ := ∑ j, α j

theorem deg_succ {n : ℕ} (α : Fin (n+1) → ℕ) : deg α = α 0 + deg (Fin.tail α) := by
  show ∑ j, α j = α 0 + ∑ j : Fin n, α j.succ
  rw [Fin.sum_univ_succ]

/-- Sections at order `b` with delay `r`. -/
def Sec {n : ℕ} (I : Set M) (r b : ℕ) : Set ((Fin n → ℕ) → M) :=
  {x | (∀ α, b ≤ deg α → x α = 0) ∧ (∀ α, deg α + r < b → x α ∈ I)}

/-- Reduction to order `a`, i.e. truncation of the coefficients. -/
def trunc {n : ℕ} (a : ℕ) (x : (Fin n → ℕ) → M) (α : Fin n → ℕ) : M :=
  if deg α < a then x α else 0

open Classical in
/-- The coefficient vector with a single entry `m` at the index `e`. -/
noncomputable def spike {n : ℕ} (e : Fin n → ℕ) (m : M) (α : Fin n → ℕ) : M :=
  if α = e then m else 0

theorem spike_self {n : ℕ} {e : Fin n → ℕ} {m : M} : spike e m e = m := by
  simp [spike]

theorem spike_ne {n : ℕ} {e : Fin n → ℕ} {m : M} {α : Fin n → ℕ} (h : α ≠ e) :
    spike e m α = 0 := by
  simp [spike, h]

/-- The monomial `t₁^k`. -/
def mono0 (s k : ℕ) : Fin (s+1) → ℕ := Fin.cons k (fun _ => 0)

theorem deg_mono0 (s k : ℕ) : deg (mono0 s k) = k := by
  unfold mono0
  rw [deg_succ, Fin.cons_zero, Fin.tail_cons]
  simp [deg]

-- Scope: exact image of the reduction from order `b` to order `a ≤ b`.
theorem image_trunc {n : ℕ} (I : Set M) (h0 : (0:M) ∈ I) (r a b : ℕ) (hab : a ≤ b) :
    trunc a '' Sec (n := n) I r b =
      {y : (Fin n → ℕ) → M | (∀ α, a ≤ deg α → y α = 0) ∧
        (∀ α, deg α + r < b → y α ∈ I)} := by
  ext y
  simp only [Set.mem_image, Set.mem_setOf_eq, Sec]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨fun α hα => ?_, fun α hα => ?_⟩
    · have h : ¬ deg α < a := by omega
      simp only [trunc, if_neg h]
    · by_cases h : deg α < a
      · simp only [trunc, if_pos h]; exact hx2 α hα
      · simp only [trunc, if_neg h]; exact h0
  · rintro ⟨hy1, hy2⟩
    refine ⟨y, ⟨fun α hα => hy1 α (le_trans hab hα), hy2⟩, ?_⟩
    funext α
    by_cases h : deg α < a
    · simp only [trunc, if_pos h]
    · simp only [trunc, if_neg h]; exact (hy1 α (by omega)).symm

-- Scope: stabilization of the image once `b ≥ a + r`.
theorem image_trunc_stable {n : ℕ} (I : Set M) (h0 : (0:M) ∈ I) (r a b : ℕ)
    (hb : a + r ≤ b) :
    trunc a '' Sec (n := n) I r b =
      {y : (Fin n → ℕ) → M | (∀ α, a ≤ deg α → y α = 0) ∧ ∀ α, y α ∈ I} := by
  rw [image_trunc I h0 r a b (by omega)]
  ext y
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun α => ?_⟩
    by_cases h : deg α < a
    · exact h2 α (by omega)
    · rw [h1 α (by omega)]; exact h0
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun α _ => h2 α⟩

-- Scope: before `a + r` the image has not stabilized (at least one variable).
theorem image_trunc_ne_stable {s : ℕ} (I : Set M) (h0 : (0:M) ∈ I) (m : M) (hm : m ∉ I)
    (r a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : b < a + r) :
    trunc a '' Sec (n := s+1) I r b ≠ trunc a '' Sec (n := s+1) I r (a + r) := by
  intro h
  have hy : spike (mono0 s (a-1)) m ∈ trunc a '' Sec (n := s+1) I r b := by
    rw [image_trunc I h0 r a b hab, Set.mem_setOf_eq]
    refine ⟨fun α hα => ?_, fun α hα => ?_⟩
    · have hne : α ≠ mono0 s (a-1) := by
        intro he; rw [he, deg_mono0] at hα; omega
      exact spike_ne hne
    · by_cases he : α = mono0 s (a-1)
      · rw [he, deg_mono0] at hα; omega
      · rw [spike_ne he]; exact h0
  rw [h, image_trunc_stable I h0 r a (a+r) le_rfl, Set.mem_setOf_eq] at hy
  have := hy.2 (mono0 s (a-1))
  rw [spike_self] at this
  exact hm this

-- Scope: sharp delay. For a ≤ b, the image at order a equals the stable one iff b ≥ a+r.
theorem stabilization_iff {s : ℕ} (I : Set M) (h0 : (0:M) ∈ I) (m : M) (hm : m ∉ I)
    (r a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    trunc a '' Sec (n := s+1) I r b = trunc a '' Sec (n := s+1) I r (a + r) ↔
      a + r ≤ b := by
  constructor
  · intro h
    by_contra hlt
    exact image_trunc_ne_stable I h0 m hm r a b ha hab (by omega) h
  · intro hb
    rw [image_trunc_stable I h0 r a b hb, image_trunc_stable I h0 r a (a+r) le_rfl]

-- Scope: exact lifting criterion for one step b → b-1, namely that the top layer lies in I.
theorem mem_image_iff_top {n : ℕ} (I : Set M) (h0 : (0:M) ∈ I) (r b : ℕ)
    (y : (Fin n → ℕ) → M) (hy : y ∈ Sec I r (b-1)) :
    y ∈ trunc (b-1) '' Sec I r b ↔ ∀ α, deg α + r + 1 = b → y α ∈ I := by
  simp only [Sec, Set.mem_setOf_eq] at hy
  rw [image_trunc I h0 r (b-1) b (Nat.sub_le b 1), Set.mem_setOf_eq]
  constructor
  · rintro ⟨_, h2⟩ α hα
    exact h2 α (by omega)
  · intro htop
    refine ⟨hy.1, fun α hα => ?_⟩
    by_cases hc : deg α + r + 1 = b
    · exact htop α hc
    · exact hy.2 α (by omega)

-- Scope: every step b → b-1 fails to be surjective (r ≥ 1, b ≥ r+1).
theorem not_surjective {s : ℕ} (I : Set M) (h0 : (0:M) ∈ I) (m : M) (hm : m ∉ I)
    (r b : ℕ) (hr : 1 ≤ r) (hb : r + 1 ≤ b) :
    ∃ y ∈ Sec (n := s+1) I r (b-1), y ∉ trunc (b-1) '' Sec (n := s+1) I r b := by
  have hyS : spike (mono0 s (b-1-r)) m ∈ Sec (n := s+1) I r (b-1) := by
    simp only [Sec, Set.mem_setOf_eq]
    refine ⟨fun α hα => ?_, fun α hα => ?_⟩
    · have hne : α ≠ mono0 s (b-1-r) := by
        intro he; rw [he, deg_mono0] at hα; omega
      exact spike_ne hne
    · have hne : α ≠ mono0 s (b-1-r) := by
        intro he; rw [he, deg_mono0] at hα; omega
      rw [spike_ne hne]; exact h0
  refine ⟨_, hyS, fun hmem => ?_⟩
  rw [mem_image_iff_top I h0 r b _ hyS] at hmem
  have := hmem (mono0 s (b-1-r)) (by rw [deg_mono0]; omega)
  rw [spike_self] at this
  exact hm this

-- Scope: the case r = 1 of the manuscript, every step b → b-1 with b ≥ 2.
theorem not_surjective_r1 {s : ℕ} (I : Set M) (h0 : (0:M) ∈ I) (m : M) (hm : m ∉ I)
    (b : ℕ) (hb : 2 ≤ b) :
    ∃ y ∈ Sec (n := s+1) I 1 (b-1), y ∉ trunc (b-1) '' Sec (n := s+1) I 1 b :=
  not_surjective I h0 m hm 1 b le_rfl hb

/-- Hockey-stick identity. -/
theorem hockey (s : ℕ) : ∀ n : ℕ,
    ∑ k ∈ Finset.range (n+1), Nat.choose (k + s) s = Nat.choose (n + s + 1) (s + 1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ihn =>
    rw [Finset.sum_range_succ, ihn]
    have h : Nat.choose (n + 1 + s + 1) (s + 1) =
        Nat.choose (n + 1 + s) s + Nat.choose (n + 1 + s) (s + 1) :=
      Nat.choose_succ_succ _ _
    have e : n + 1 + s = n + s + 1 := by omega
    rw [h, e]
    omega

theorem card_deg_eq : ∀ (s i : ℕ) (F : Finset (Fin (s+1) → ℕ)),
    (∀ α, α ∈ F ↔ deg α = i) → F.card = Nat.choose (i + s) s := by
  intro s
  induction s with
  | zero =>
    intro i F hF
    have hFeq : F = {fun _ => i} := by
      ext α
      rw [hF, Finset.mem_singleton, deg_succ]
      have hz : deg (Fin.tail α) = 0 := by simp [deg]
      rw [hz, add_zero]
      constructor
      · intro h
        funext j
        refine Fin.cases ?_ (fun k => Fin.elim0 k) j
        exact h
      · intro h
        simp [h]
    rw [hFeq, Finset.card_singleton, Nat.choose_zero_right]
  | succ s ih =>
    intro i F hF
    have hmaps : ∀ α ∈ F, deg (Fin.tail α) ∈ Finset.range (i+1) := by
      intro α hα
      have h1 := (hF α).mp hα
      rw [deg_succ] at h1
      rw [Finset.mem_range]; omega
    have hfib : ∀ k ∈ Finset.range (i+1),
        (F.filter (fun α => deg (Fin.tail α) = k)).card = Nat.choose (k + s) s := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hinj : Set.InjOn (fun α : Fin (s+1+1) → ℕ => Fin.tail α)
          ↑(F.filter (fun α => deg (Fin.tail α) = k)) := by
        intro α hα β hβ hab
        rw [Finset.mem_coe, Finset.mem_filter] at hα hβ
        have e1 := (hF α).mp hα.1
        have e2 := (hF β).mp hβ.1
        rw [deg_succ] at e1 e2
        have h0 : α 0 = β 0 := by omega
        have hab' : Fin.tail α = Fin.tail β := hab
        rw [← Fin.cons_self_tail α, ← Fin.cons_self_tail β, h0, hab']
      rw [← Finset.card_image_of_injOn hinj]
      apply ih k
      intro β
      rw [Finset.mem_image]
      constructor
      · rintro ⟨α, hα, rfl⟩
        rw [Finset.mem_filter] at hα
        exact hα.2
      · intro hβ
        refine ⟨Fin.cons (i - k) β, ?_, Fin.tail_cons _ _⟩
        rw [Finset.mem_filter, Fin.tail_cons]
        refine ⟨(hF _).mpr ?_, hβ⟩
        rw [deg_succ, Fin.cons_zero, Fin.tail_cons]
        omega
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun α : Fin (s+1+1) → ℕ => deg (Fin.tail α)) hmaps]
    refine (Finset.sum_congr rfl hfib).trans ?_
    rw [hockey s i, Nat.add_assoc]

-- Scope: the set of degree-i monomials in n variables is finite.
theorem exists_monomial_finset (n i : ℕ) :
    ∃ F : Finset (Fin n → ℕ), ∀ α, α ∈ F ↔ deg α = i := by
  have hfin : ({α : Fin n → ℕ | deg α = i} : Set (Fin n → ℕ)).Finite := by
    refine Set.Finite.subset (Set.Finite.pi (fun _ => Set.finite_Iic i)) ?_
    intro α hα
    rw [Set.mem_univ_pi]
    intro j
    have hα' : deg α = i := hα
    have hle : α j ≤ ∑ k, α k :=
      Finset.single_le_sum (f := α) (fun k _ => Nat.zero_le (α k)) (Finset.mem_univ j)
    have hd : deg α = ∑ k, α k := rfl
    exact Set.mem_Iic.mpr (by omega)
  exact ⟨hfin.toFinset, fun α => by simp⟩

-- Scope: number of degree-i monomials in n ≥ 1 variables is choose (i+n-1) (n-1).
theorem card_monomials (n : ℕ) (hn : 1 ≤ n) (i : ℕ) (F : Finset (Fin n → ℕ))
    (hF : ∀ α, α ∈ F ↔ deg α = i) : F.card = Nat.choose (i + n - 1) (n - 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  rw [card_deg_eq t i F hF]
  rw [show i + (t + 1) - 1 = i + t by omega, show t + 1 - 1 = t by omega]

end AdicBlocks

#print axioms AdicBlocks.image_trunc
#print axioms AdicBlocks.image_trunc_stable
#print axioms AdicBlocks.image_trunc_ne_stable
#print axioms AdicBlocks.stabilization_iff
#print axioms AdicBlocks.mem_image_iff_top
#print axioms AdicBlocks.not_surjective
#print axioms AdicBlocks.not_surjective_r1
#print axioms AdicBlocks.card_deg_eq
#print axioms AdicBlocks.exists_monomial_finset
#print axioms AdicBlocks.card_monomials
