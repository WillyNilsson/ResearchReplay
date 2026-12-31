module

public import Nilsson.RankOneSampleBound

/-! From raw rank tests to quotient tests and then maximal ranks. -/

@[expose] public section
noncomputable section
namespace Nilsson.Sampling
open Module LinearMap Finset AllRanks
open scoped Classical
open Binary (F)

attribute [local instance] Draw.samples Draw.gv Draw.ga Draw.gw Draw.mv Draw.ma Draw.mw
  Draw.fv Draw.fa Draw.fw Draw.sourceFT Draw.targetFT Draw.targetDualFT

namespace Draw
variable {X : Type*} (C : Draw X)

theorem rankOneFlat_iff :
    C.rankOneFlat ↔
      ∀ x : C.V, C.p x ≠ 0 → ∀ l : Dual F C.W, l ≠ 0 →
      (∀ y : C.V, C.p y = 0 → l (C.T y) = 0) →
      ∑ a, C.weight a * Binary.sign (l (C.perturb a (C.p x))) = 0 := by
  constructor
  · intro h x hx l hl vanish
    let L := (forced C.p C.T).liftQ l (by
      rintro _ ⟨y,hy,rfl⟩
      exact mem_ker.mpr (vanish y (mem_ker.mp hy)))
    have hn : L ≠ 0 := by
      intro he
      apply hl
      exact LinearMap.ext fun y => DFunLike.congr_fun he ((forced C.p C.T).mkQ y)
    have hq : (ker C.p).mkQ x ≠ 0 := by
      intro he
      exact hx (mem_ker.mp ((Submodule.Quotient.mk_eq_zero _).mp he))
    exact h _ hq L hn
  intro h x hx L hn
  obtain ⟨y,rfl⟩ := (ker C.p).mkQ_surjective x
  have hp : C.p y ≠ 0 := fun hy =>
    hx ((Submodule.Quotient.mk_eq_zero _).mpr (mem_ker.mpr hy))
  have hl : L.comp (forced C.p C.T).mkQ ≠ 0 := by
    intro he
    apply hn
    apply LinearMap.ext
    intro z
    obtain ⟨t,rfl⟩ := (forced C.p C.T).mkQ_surjective z
    exact DFunLike.congr_fun he t
  refine h y hp _ hl ?_
  intro z hz
  have he : (forced C.p C.T).mkQ (C.T z) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨z,mem_ker.mpr hz,rfl⟩
  rw [comp_apply,he,map_zero]

theorem rankOneFlat_point :
    C.rankOneFlat ↔ ∀ x : C.sourceQ, x ≠ 0 → ∀ y : C.targetQ,
      Binary.push (fun a => noise C.p C.T (C.perturb a) x) C.weight y =
        C.total / Fintype.card C.targetQ :=
  Binary.rankOne_iff (fun a => noise C.p C.T (C.perturb a)) C.weight

theorem full_implies_flat (c : ℝ)
    (h : Binary.push C.perturb C.weight = fun _ => c) : C.rankOneFlat := by
  let := AllRanks.finite_maps F C.A C.W
  let := Fintype.ofFinite (C.A →ₗ[F] C.W)
  rw [rankOneFlat_iff]
  exact fun x hx l hl _ => Binary.full_implies_rankOne C.perturb C.weight c h _ hx l hl

def lowRank (d : ℕ) (ε : ℝ) :=
  Binary.LowRank (fun a => noise C.p C.T (C.perturb a)) C.weight d ε

def deficient (d : ℕ) :=
  mass C.weight (fun a => finrank F (range (C.T + (C.perturb a).comp C.p)) + d ≤
    Defect.capacity C.p C.T)

theorem lowRank_tail (d : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (h : C.lowRank d ε) :
    let m := finrank F C.sourceQ
    let n := finrank F C.targetQ
    C.deficient d * 2^(d*(Nat.dist m n + d)) ≤
      4 * (C.total + (2^(d*max m n) - 1) * ε) := by
  have he (a : C.Ω) :
      finrank F (range (C.T + (C.perturb a).comp C.p)) + d ≤ Defect.capacity C.p C.T ↔
      finrank F (range (induced C.p C.T (C.perturb a))) + d ≤
        min (finrank F C.sourceQ) (finrank F C.targetQ) := by
    rw [Defect.rank_formula,Defect.capacity_eq,Nat.add_right_comm _ _ d,Nat.add_le_add_iff_right]
  unfold deficient
  simp_rw [he]
  exact Binary.lowRank_tail (base C.p C.T) _ _ _ _ C.pos hε h

end Draw
end Nilsson.Sampling
end
