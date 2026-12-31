module

public import Nilsson.RankOneSampleBias
public import Nilsson.AllRanksLaw
import Mathlib.Tactic.Ring

/-! Exact weighted frame moments from restrictions. -/

@[expose] public section
noncomputable section
namespace Nilsson.Sampling.Frames
open Module LinearMap Finset AllRanks
open scoped Classical

variable {k V W Ω : Type*} [Field k] [Finite k]
  [AddCommGroup V] [Module k V] [Finite V]
  [AddCommGroup W] [Module k W] [Finite W] [Fintype Ω]

omit [Finite W] in
theorem frame_card (g : V →ₗ[k] W) (d : ℕ) :
    Nat.card {i : Frame k V d // g.comp i.val = 0} =
      ways (Nat.card k) (finrank k (ker g)) d := by
  let e : {i : Frame k V d // g.comp i.val = 0} ≃ Frame k (ker g) d :=
    { toFun := fun i =>
        ⟨i.val.val.codRestrict _ (fun x => mem_ker.mpr (DFunLike.congr_fun i.property x)),
          fun _ _ he => i.val.property (congrArg Subtype.val he)⟩
      invFun := fun j =>
        ⟨⟨(ker g).subtype.comp j.val,Subtype.val_injective.comp j.property⟩,
          LinearMap.ext fun x => mem_ker.mp (j.val x).property⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [Nat.card_congr e,injections_count,finrank_pi,Fintype.card_fin]

variable (f : Ω → (V →ₗ[k] W)) (w : Ω → ℝ)

omit [Finite W] in
theorem weighted_frames (d : ℕ) [Fintype (Frame k V d)] :
    (∑ a, w a * ways (Nat.card k) (finrank k V - finrank k (range (f a))) d) =
    ∑ i : Frame k V d, mass w (fun a => (f a).comp i.val = 0) := by
  unfold mass
  rw [sum_comm (s := (univ : Finset (Frame k V d)))]
  refine sum_congr rfl fun a _ => ?_
  have h : finrank k V - finrank k (range (f a)) = finrank k (ker (f a)) := by
    have := (f a).finrank_range_add_finrank_ker
    omega
  rw [h,← frame_card, Nat.card_eq_fintype_card (α :=
    {i : Frame k V d // (f a).comp i.val = 0}),Fintype.card_subtype,
    ← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

def moment {Ω : Type*} [Fintype Ω] (q : ℕ) (z : Ω → ℕ) (w : Ω → ℝ) (d : ℕ) :=
  ∑ a, w a * ways q (z a) d

omit [Finite W] in
theorem weighted_moment (d : ℕ) (ε : ℝ)
    (h : ∀ i : Frame k V d, |mass w (fun a => (f a).comp i.val = 0) -
      (∑ a, w a) / (Nat.card k:ℝ)^(d * finrank k W)| ≤ ε) :
    |moment (Nat.card k) (fun a => finrank k V - finrank k (range (f a))) w d -
      (∑ a, w a) / (Nat.card k:ℝ)^(d * finrank k W) * ways (Nat.card k) (finrank k V) d| ≤
      ε * ways (Nat.card k) (finrank k V) d := by
  let := finite_maps k (Fin d → k) V
  let := Fintype.ofFinite (Frame k V d)
  let c := (∑ a, w a) / (Nat.card k:ℝ)^(d * finrank k W)
  have hc : Fintype.card (Frame k V d) = ways (Nat.card k) (finrank k V) d := by
    rw [← Nat.card_eq_fintype_card,injections_count,finrank_pi,Fintype.card_fin]
  have he (r : ℝ) : r * ways (Nat.card k) (finrank k V) d = ∑ _ : Frame k V d, r := by
    rw [sum_const,card_univ,nsmul_eq_mul,hc,mul_comm]
  rw [moment,weighted_frames,he,he ε,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => h i)

end Nilsson.Sampling.Frames
end
