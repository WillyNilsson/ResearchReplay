module

public import Nilsson.RankSlots
public import Nilsson.FiniteCycleComparison
public import Nilsson.FiniteCycleGrowth

/-! Recover the one defect and the obstruction coefficient from the two
finite ranks and from a pair of growth exponents. -/
@[expose] public section
noncomputable section
namespace Nilsson.CycleRank.Strings
open Module LinearMap FiniteCycle
open scoped Classical

variable {K E W : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    [Module ℚ E] [IsScalarTower ℚ K E] [FiniteDimensional K E]
    [AddCommGroup W] [Module K W] [Module ℚ W] [IsScalarTower ℚ K W]
    [FiniteDimensional K W] {r d : ℕ}
    {S : Strings K E (r+1)} {A : Subalgebra ℚ (End K E)}
    (T : S.Slots A W d) (hL : S.L ∈ A) (h : S.Prior A)

/-- Rationality can be checked on the actual section actions. -/
def Slots.Traces : Prop :=
  ∀ y ∈ T.alg, ∃ c : ℚ, algebraMap ℚ K c = trace K ((S.grade r) × W) y

include T in
theorem Slots.rational (ht : T.Traces) : Traced (S.full A hL r) := by
  intro f hf
  obtain ⟨c,hc⟩ := ht _ (T.supported hL hf)
  refine ⟨c,?_⟩
  simpa [CycleRank.block,trace_prodMap'] using hc

variable {F : Type*} [Field F] [CharZero F] {v w a : ℕ} {p D G : ℕ → ℕ}

include h in
/-- Proposition constant, with the exact first difference and all positive
realization multiples covered by the same rank identity. -/
theorem Slots.common (ht : T.Traces) (hp : p 0 = 1) (hw : v < w)
    (lo : Section F p v (S.s A hL) D a) (hi : Section F p w (S.s A hL) G a) :
    ∃ t, Difference D G t (v/a+1) (S.B A) ∧
      (S.B A ↔ S.s A hL = 0) ∧
      S.s A hL = a * (t-1) - v ∧
      defect (S.action A hL r (by omega)) = S.s A hL ∧
      (∀ N, Cup.mass (S.action A hL r (by omega)) 1 N = (N:ℚ)^2 * (S.s A hL : ℚ) / 2) ∧
      ∀ C X Y : ℝ, X = g r ((v:ℝ)+S.s A hL)+C →
        Y = g r ((w:ℝ)+S.s A hL)+C →
        (S.s A hL : ℝ) = (Y-X-g r w+g r v)/(w-v : ℝ) := by
  have tr := T.rational hL ht
  have hb := S.vanishing A hL h tr
  obtain ⟨_,hv,hs,_⟩ := lo.series
  refine ⟨_,FiniteCycle.finite hp hw hb lo hi,hb,?_,S.constant A hL h tr,?_,?_⟩
  · rw [Nat.add_sub_cancel,Nat.mul_div_cancel' (dvd_add hv hs),Nat.add_sub_cancel_left]
  · intro N
    simpa only [Nat.add_sub_cancel_left] using S.mass A hL h tr N
  intro C X Y hx hy
  exact FiniteCycle.diff (by exact_mod_cast hw.ne') hx hy

end Nilsson.CycleRank.Strings
