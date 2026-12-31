module

public import Nilsson.Draws

/-! The inert-coordinate rank problem as a mixture component, including
arbitrary multiplicities of labels over each solution of the fixed
entry equations. -/
@[expose] public section
noncomputable section
namespace Nilsson
open Module LinearMap Sampling
open scoped Classical

namespace Sampling.Binary
variable {Ω U V : Type*} [Fintype Ω] [Fintype U]

theorem push_comp (f : Ω → U) (g : U → V) (w : Ω → ℝ) :
    push (g ∘ f) w = push g (push f w) := by
  ext v
  exact (push_mass f w (fun u => g u = v)).symm

theorem push_flat (g : U → V) (c : ℝ) (n : ℕ)
    (h : ∀ v, Nat.card {u // g u = v} = n) :
    push g (fun _ => c) = fun _ => (n:ℝ) * c := by
  ext v
  unfold push
  rw [← h v,Nat.card_eq_fintype_card,Fintype.card_subtype,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul]

theorem flat_deviation [Nonempty U] (c : ℝ) : deviation (fun _ : U => c) = 0 := by
  have hn : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simp [deviation,nsmul_eq_mul,mul_div_cancel_left₀ _ hn]

theorem deviation_contract [Nonempty U] [Fintype V] (f : U → V) (w : U → ℝ)
    (n : ℕ) (h : ∀ v, Nat.card {u // f u = v} = n) :
    deviation (push f w) ≤ deviation w := by
  let c : ℝ := (∑ u, w u) / Fintype.card U
  have he : push f (fun _ => c) = fun _ => (∑ u, w u) / Fintype.card V := by
    rw [push_flat f _ n h]
    ext v
    have hc := Inert.fiber_all f n h
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hc
    have hp : (Fintype.card U : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    have hq : (Fintype.card V : ℝ) ≠ 0 := by
      let : Nonempty V := Nonempty.map f ‹_›
      exact_mod_cast Fintype.card_pos.ne'
    unfold c
    rw [← mul_div_assoc,div_eq_div_iff hp hq,hc,Nat.cast_mul]
    ring
  unfold deviation
  rw [push_total,← push_total f (fun u => max (w u - c) 0)]
  apply Finset.sum_le_sum
  intro v _
  refine max_le ?_ (push_nonnegative f _ (fun u => le_max_right _ _) v)
  rw [← show push f (fun _ => c) v = _ from congrFun he v]
  unfold push
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro u _
  split
  · exact le_max_left _ _
  rw [sub_zero]

end Sampling.Binary

namespace Inert
attribute [local instance] Draw.samples Draw.gv Draw.ga Draw.gw Draw.mv Draw.ma Draw.mw
  Draw.fv Draw.fa Draw.fw Draw.finiteMaps Draw.mapsFT
open Binary (F)
variable {ι κ I ρ V B W Ω : Type} {X : Type*}
  [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I]
  [AddCommGroup V] [Module F V] [AddCommGroup B] [Module F B]
  [AddCommGroup W] [Module F W] [Finite V] [Finite W] [Fintype Ω]
  (M : Matrix ι κ F) (b : ι → F) (D : Finset κ)
  (e : ρ × I ≃ D) (w : (ρ → F) ≃ₗ[F] W) (s : System F I V B W)
  (a : Ω → Solutions M b) (mass : Ω → ℝ) (pos : ∀ x, 0 ≤ mass x)
  (label : Ω → X)

def draw : Draw X where
  Ω := Ω
  V := ker s.fixed
  A := Gauge F I
  W := W
  p := s.p
  T := s.T
  perturb := rawMap M b D e w ∘ a
  weight := mass
  pos := pos
  label := label

omit [Fintype ι] [DecidableEq κ] in
theorem regular_iff (d : ℕ) :
    (draw M b D e w s a mass pos label).regular d ↔
      s.Rigid ∧ d ≤ Nat.dist (finrank F (ker s.fixed)) (finrank F W) :=
  and_congr s.rigid_iff.symm Iff.rfl

omit [Fintype ι] [DecidableEq κ] in
theorem rank_test (x : Ω) :
    ¬ (draw M b D e w s a mass pos label).bad (rawMap M b D e w (a x)) ↔
      successful M b D e w s (a x) := by
  unfold successful test
  rw [s.full_iff]
  let L := s.T + (rawMap M b D e w (a x)).comp s.p
  change ¬ finrank F (range L) < _ ↔ _
  exact ⟨fun h => le_antisymm (le_min L.finrank_range_le (Submodule.finrank_le _)) (le_of_not_gt h),
    fun h => h.not_lt⟩

/-- Uniform aggregate masses on the raw solutions suffice.
They may come from different numbers of labelled samples. -/
theorem flat_tv (h : SupportBound M D) (c : ℝ)
    (flat : Binary.push a mass = fun _ => c) :
    (draw M b D e w s a mass pos label).tv = 0 := by
  let := Fintype.ofFinite (Solutions M b)
  have he : Binary.push (rawMap M b D e w ∘ a) mass = fun _ =>
      ((Nat.card F ^ (Fintype.card κ - (Fintype.card ι + D.card)) : ℕ) : ℝ) * c := by
    rw [Binary.push_comp,flat]
    exact Binary.push_flat _ _ _ (raw_fiber M b D e w h)
  let : Finite (Gauge F I →ₗ[F] W) := Finite.of_injective
    (fun f : Gauge F I →ₗ[F] W => ⇑f) DFunLike.coe_injective
  let := Fintype.ofFinite (Gauge F I →ₗ[F] W)
  unfold Draw.tv
  change deviation (Binary.push (rawMap M b D e w ∘ a) mass) = 0
  rw [he]
  exact Binary.flat_deviation _

theorem flat_loss (h : SupportBound M D) (c : ℝ)
    (flat : Binary.push a mass = fun _ => c)
    (d : ℕ) (rigid : s.Rigid) (gap : d ≤ Nat.dist (finrank F (ker s.fixed)) (finrank F W)) :
    (draw M b D e w s a mass pos label).loss d = 0 := by
  have hr := (regular_iff M b D e w s a mass pos label d).mpr ⟨rigid,gap⟩
  rw [Draw.loss,ite_eq_left hr,flat_tv M b D e w s a mass pos label h c flat]
  exact min_eq_left (Real.sqrt_nonneg _)

theorem raw_tv [Fintype (Solutions M b)] (h : SupportBound M D) :
    (draw M b D e w s a mass pos label).tv ≤ deviation (Binary.push a mass) := by
  obtain ⟨x,hx,_⟩ := solve_with_prescribed M D h b 0
  let : Nonempty (Solutions M b) := ⟨⟨x,hx⟩⟩
  let : Finite (Gauge F I →ₗ[F] W) := Finite.of_injective
    (fun f : Gauge F I →ₗ[F] W => ⇑f) DFunLike.coe_injective
  let := Fintype.ofFinite (Gauge F I →ₗ[F] W)
  unfold Draw.tv
  change deviation (Binary.push (rawMap M b D e w ∘ a) mass) ≤ _
  rw [Binary.push_comp]
  exact Binary.deviation_contract _ _ _ (raw_fiber M b D e w h)

end Inert
end Nilsson
