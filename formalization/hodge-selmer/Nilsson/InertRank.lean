module

public import Nilsson.InertSampling
public import Nilsson.InertSystem

/-! Conditional rank law from a single affine system on all the
random entries, allowing correlated constraints before deletion. -/
@[expose] public section
noncomputable section
namespace Nilsson.Inert
open Module LinearMap Matrix

variable {k ι κ I ρ V B W : Type*} [Field k] [Fintype ι] [Fintype κ] [DecidableEq κ]
  [Fintype I] [DecidableEq I] [AddCommGroup V] [Module k V]
  [AddCommGroup B] [Module k B] [AddCommGroup W] [Module k W]
  (M : Matrix ι κ k) (b : ι → k) (D : Finset κ)
  (e : ρ × I ≃ D) (w : (ρ → k) ≃ₗ[k] W)
  (s : System k I V B W)

def test (x : Solutions M b) := s.stacked (rawMap M b D e w x)

omit [Fintype ι] [DecidableEq κ] in
theorem test_apply (x : Solutions M b) (v : V) :
    test M b D e w s x v = (s.fixed v, s.terms v +
      w (fun r => ∑ i, x.val (e (r,i)).val * (s.inert v (some i) - s.inert v none))) := by
  rw [test,s.stacked_apply,rawMap_apply]

variable [Finite k] [Finite W]

theorem quotient_event (h : SupportBound M D)
    (P : ((ker s.fixed ⧸ ker s.p) →ₗ[k] (W ⧸ forced s.p s.T)) → Prop) :
    Nat.card {x : Solutions M b // P (induced s.p s.T (rawMap M b D e w x))} =
    Nat.card {f // P f} * Nat.card (ker (noise s.p s.T)) *
      Nat.card k ^ (Fintype.card κ - (Fintype.card ι + D.card)) := by
  rw [raw_event M b D e w h (fun u => P (induced s.p s.T u)),induced_event_card]

variable [Finite V]

def successful (x : Solutions M b) : Prop :=
  finrank k (range (test M b D e w s x)) = s.capacity

def failed (x : Solutions M b) : Prop :=
  finrank k (range (test M b D e w s x)) < s.capacity

theorem maximal_exact (h : SupportBound M D) (rigid : s.Rigid) :
    let m := finrank k (ker s.fixed ⧸ ker s.p)
    let n := finrank k (W ⧸ forced s.p s.T)
    Nat.card {x : Solutions M b // successful M b D e w s x} =
      (∏ i : Fin (min m n), (Nat.card k ^ max m n - Nat.card k ^ i.val)) *
        Nat.card k ^ (Fintype.card I * finrank k W - m * n) *
        Nat.card k ^ (Fintype.card κ - (Fintype.card ι + D.card)) := by
  dsimp only
  unfold successful test
  simp_rw [s.full_iff]
  rw [raw_event M b D e w h (fun u => finrank k (range (s.T + u.comp s.p)) =
    min (finrank k (ker s.fixed)) (finrank k W)),conditional_rank_exact _ _ (s.rigid_iff.mp rigid),
    gauge_dim]

theorem failure_bound (h : SupportBound M D) (rigid : s.Rigid) :
    Nat.card {x : Solutions M b // failed M b D e w s x} *
      Nat.card k ^ Nat.dist (finrank k (ker s.fixed)) (finrank k W) ≤ Nat.card (Solutions M b) := by
  let : Finite (Gauge k I →ₗ[k] W) :=
    Finite.of_injective (fun f : Gauge k I →ₗ[k] W => ⇑f) DFunLike.coe_injective
  unfold failed test
  simp_rw [s.bad_iff]
  rw [raw_event M b D e w h (fun u => finrank k (range (s.T + u.comp s.p)) <
    min (finrank k (ker s.fixed)) (finrank k W)),fiber_all _ _ (raw_fiber M b D e w h),
    Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (conditional_rank_bound s.p s.T (s.rigid_iff.mp rigid))

theorem failure_probability (h : SupportBound M D) (rigid : s.Rigid) :
    (Nat.card {x : Solutions M b // failed M b D e w s x} : ℚ) / Nat.card (Solutions M b) ≤
      1 / (Nat.card k : ℚ) ^ Nat.dist (finrank k (ker s.fixed)) (finrank k W) := by
  obtain ⟨x,hx,_⟩ := solve_with_prescribed M D h b 0
  let : Nonempty (Solutions M b) := ⟨⟨x,hx⟩⟩
  have hΩ : (0:ℚ) < Nat.card (Solutions M b) := by
    exact_mod_cast Nat.card_pos (α := Solutions M b)
  have hk : (0:ℚ) < Nat.card k := by exact_mod_cast Nat.card_pos (α := k)
  rw [div_le_div_iff₀ hΩ (pow_pos hk _),one_mul]
  exact_mod_cast failure_bound M b D e w s h rigid

end Nilsson.Inert
