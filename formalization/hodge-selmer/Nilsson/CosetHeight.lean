module

public import Nilsson.CosetTransfer
public import Mathlib.Order.LiminfLimsup

/-!
Passing finite multiplicity bounds to a positive lower proportion
in an abstract real height parameter.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian

open Filter

def proportion (a total : ℝ → ℕ) :=
  liminf (fun x => (a x : ℝ) / total x) atTop

theorem height_transfer (a b total : ℝ → ℕ)
    (pa : 0 < proportion a total) (ub : ∀ᶠ x in atTop, b x ≤ total x)
    (pos : ∀ᶠ x in atTop, 0 < total x)
    (K D : ℝ) (hk : 0 < K) (hd : 0 < D)
    (growth : ∀ᶠ x in atTop, (total (x*K) : ℝ) ≤ D * total x)
    (m : ℕ) (hm : 0 < m)
    (h : ∀ᶠ x in atTop, a x ≤ m * b (x*K)) :
    0 < proportion b total := by
  obtain ⟨ε,hε,he⟩ := exists_between pa
  have ha : ∀ᶠ x in atTop, ε < (a x : ℝ) / total x :=
    eventually_lt_of_lt_liminf he ⟨0,eventually_map.2 <| Eventually.of_forall fun x => by
      change 0 ≤ (a x : ℝ) / total x
      positivity⟩
  have hc : (atTop : Filter ℝ).IsBoundedUnder (· ≤ ·)
      (fun x => (b x : ℝ) / total x) := by
    refine ⟨1,eventually_map.2 ?_⟩
    filter_upwards [ub,pos] with x hx hpos
    exact (div_le_one (by exact_mod_cast hpos : (0:ℝ) < total x)).mpr (by exact_mod_cast hx)
  have hc' : (0:ℝ) < m := by exact_mod_cast hm
  refine lt_of_lt_of_le (show 0 < ε / (D*m) by positivity)
    (le_liminf_of_le hc.isCoboundedUnder_ge ?_)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (((ha.and pos).and growth).and h)
  filter_upwards [eventually_ge_atTop (N*K),pos] with x hx hpos
  let t := x / K
  have ht : t*K = x := div_mul_cancel₀ _ hk.ne'
  obtain ⟨⟨⟨hεa,hpt⟩,hg⟩,hab⟩ := hN t ((le_div_iff₀ hk).mpr hx)
  rw [ht] at hg hab
  have he' : ε * (total t : ℝ) < a t := (lt_div_iff₀ (by exact_mod_cast hpt)).mp hεa
  have hb : (a t : ℝ) ≤ (m : ℝ) * b x := by exact_mod_cast hab
  change ε / (D*m) ≤ (b x : ℝ) / total x
  rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hpos)]
  calc
    _ ≤ ε * (D * total t) := mul_le_mul_of_nonneg_left hg hε.le
    _ = D * (ε * total t) := by ring
    _ ≤ D * (m * (b x : ℝ)) := mul_le_mul_of_nonneg_left (he'.le.trans hb) hd.le
    _ = b x * (D * (m:ℝ)) := by ring

end Nilsson.Hessian
