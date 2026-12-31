module

public import Nilsson.RankOneSampleFlat
public import Nilsson.AllRanksTail
import Mathlib.Tactic.Ring

/-! A frame incidence bound for arbitrary nonnegative sampling weights
over every finite field. The only required probabilities concern
the restriction to each d-dimensional subspace. -/

@[expose] public section
noncomputable section
namespace Nilsson.Sampling.Frames
open Module LinearMap Finset AllRanks
open scoped Classical

variable {k V W Ω : Type*} [Field k] [Finite k]
  [AddCommGroup V] [Module k V] [Finite V]
  [AddCommGroup W] [Module k W] [Finite W] [Fintype Ω]

abbrev Frame (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V] (d : ℕ) :=
  Injections k (Fin d → k) V

omit [Finite W] in
theorem incidence (g : V →ₗ[k] W) (d : ℕ)
    (h : finrank k (range g) + d ≤ finrank k V) :
    ways (Nat.card k) d d ≤ Nat.card {i : Frame k V d // g.comp i.val = 0} := by
  let E := Fin d → k
  let := finite_maps k E V
  have he : finrank k E ≤ finrank k (ker g) := by
    have := g.finrank_range_add_finrank_ker
    rw [show finrank k E = d by simp [E]]
    omega
  obtain ⟨i,hi⟩ := finrank_le_iff_exists_linearMap.mp he
  let enc : (E ≃ₗ[k] E) → {i : Frame k V d // g.comp i.val = 0} := fun a =>
    ⟨⟨(ker g).subtype.comp (i.comp a.toLinearMap),
      Subtype.val_injective.comp (hi.comp a.injective)⟩,
      LinearMap.ext fun x => mem_ker.mp (i (a x)).property⟩
  rw [← automorphism_count]
  apply Nat.card_le_card_of_injective enc
  intro a b hab
  apply LinearEquiv.ext
  intro x
  exact hi (Subtype.ext (congrArg (fun z => z.val.val x) hab))

variable (f : Ω → (V →ₗ[k] W)) (w : Ω → ℝ)

omit [Finite W] in
theorem weighted_incidence (pos : ∀ a, 0 ≤ w a) (d : ℕ) [Fintype (Frame k V d)] :
    mass w (fun a => finrank k (range (f a)) + d ≤ finrank k V) * ways (Nat.card k) d d ≤
    ∑ i : Frame k V d, mass w (fun a => (f a).comp i.val = 0) := by
  unfold mass
  rw [sum_comm (s := (univ : Finset (Frame k V d))),sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  split
  next h =>
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pos a)
    have hh := incidence (f a) d h
    rw [Nat.card_eq_fintype_card (α := {i : Frame k V d // (f a).comp i.val = 0}),
      Fintype.card_subtype] at hh
    exact_mod_cast hh
  rw [zero_mul]
  exact mul_nonneg (by positivity) (pos a)

omit [Finite W] in
theorem weighted_kernel (pos : ∀ a, 0 ≤ w a) (d : ℕ) (B : ℝ)
    (h : ∀ i : Frame k V d, mass w (fun a => (f a).comp i.val = 0) *
      (Nat.card k:ℝ)^(d * finrank k W) ≤ B) :
    mass w (fun a => finrank k (range (f a)) + d ≤ finrank k V) * ways (Nat.card k) d d *
      (Nat.card k:ℝ)^(d * finrank k W) ≤ B * ways (Nat.card k) (finrank k V) d := by
  let := finite_maps k (Fin d → k) V
  let := Fintype.ofFinite (Frame k V d)
  refine (mul_le_mul_of_nonneg_right (weighted_incidence f w pos d) (by positivity)).trans ?_
  rw [sum_mul]
  have hh := sum_le_sum (s := univ) (fun i _ => h i)
  have hc : Fintype.card (Frame k V d) = ways (Nat.card k) (finrank k V) d := by
    rw [← Nat.card_eq_fintype_card,injections_count,finrank_pi,Fintype.card_fin]
  rwa [sum_const,card_univ,nsmul_eq_mul,hc,mul_comm _ B] at hh

/-- Only the smaller side of the rectangle needs the pointwise condition. -/
theorem weighted_bound (pos : ∀ a, 0 ≤ w a) (d : ℕ) (B : ℝ)
    (h : finrank k V ≤ finrank k W → ∀ i : Frame k V d,
      mass w (fun a => (f a).comp i.val = 0) * (Nat.card k:ℝ)^(d * finrank k W) ≤ B)
    (h' : finrank k W < finrank k V → ∀ i : Frame k (Dual k W) d,
      mass w (fun a => (f a).dualMap.comp i.val = 0) * (Nat.card k:ℝ)^(d * finrank k V) ≤ B) :
    let m := min (finrank k V) (finrank k W)
    let n := max (finrank k V) (finrank k W)
    mass w (fun a => finrank k (range (f a)) + d ≤ m) * ways (Nat.card k) d d *
      (Nat.card k:ℝ)^(d*n) ≤ B * ways (Nat.card k) m d := by
  dsimp only
  rcases le_or_gt (finrank k V) (finrank k W) with he|he
  · rw [min_eq_left he,max_eq_right he]
    exact weighted_kernel f w pos d B (h he)
  let := finite_maps k W k
  let := finite_maps k V k
  have hd := weighted_kernel (fun a => (f a).dualMap) w pos d B
  simp only [Subspace.dual_finrank_eq,finrank_range_dualMap_eq_finrank_range] at hd
  rw [min_eq_right he.le,max_eq_left he.le]
  exact hd (h' he)

end Nilsson.Sampling.Frames
end
