module

public import Nilsson.ShaBaseMinimal
public import Nilsson.ShaBaseDoubles
public import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic.Linarith

/-! The finite two-primary quotient after choosing a minimal radical.
Its perfect alternating pairing is used on the whole group. The
restriction to two-torsion is proved nondegenerate. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase
open LinearMap Module Finset
open scoped Classical

structure Realization {V : Type*} [AddCommGroup V] [Module F V] (B : Pairing V)
    (G C : Type*) [AddCommGroup G] [AddCommGroup C] where
  primary : Primary G
  proj : V →+ G
  killed : ∀ x, (2:ℕ) • proj x = 0
  spans : ∀ g, (2:ℕ) • g = 0 → ∃ x, proj x = g
  pair : G →+ G →+ C
  alt : ∀ g, pair g g = 0
  faithful : ∀ g, (∀ t, pair g t = 0) → g = 0
  matches_zero : ∀ x y, B x y = 0 ↔ pair (proj x) (proj y) = 0

namespace Realization
variable {V G C : Type*} [AddCommGroup V] [Module F V] [Finite V]
  [AddCommGroup G] [AddCommGroup C] {B : Pairing V}
  (R : Realization B G C)

omit [Finite V] in
theorem lift_double (g : G) (hg : Double g) : ∃ x : ker B, R.proj x = g := by
  obtain ⟨x,hx⟩ := R.spans g hg.2.1
  refine ⟨⟨x,mem_ker.mpr ?_⟩,hx⟩
  apply LinearMap.ext
  intro y
  rw [LinearMap.zero_apply,R.matches_zero,hx]
  obtain ⟨z,hz⟩ := hg.2.2
  rw [← hz]
  change R.pair.flip (R.proj y) ((2:ℕ) • z) = 0
  rw [map_nsmul]
  change (2:ℕ) • R.pair z (R.proj y) = 0
  rw [← map_nsmul,R.killed,map_zero]

include R

/-- No finiteness assumption on G is needed. There are finitely many
two-torsion representatives. Choose one detecting partner per nonzero
representative and bound their orders simultaneously. -/
theorem exponent : ∃ n : ℕ, ∀ g : G, (2^n : ℕ) • g = 0 := by
  let := Fintype.ofFinite V
  have detects (x : V) : ∃ t : G, R.pair (R.proj x) t = 0 → R.proj x = 0 := by
    by_cases hz : R.proj x = 0
    · exact ⟨0,fun _ => hz⟩
    obtain ⟨t,ht⟩ := not_forall.mp (mt (R.faithful _) hz)
    exact ⟨t,fun he => (ht he).elim⟩
  choose t ht using detects
  choose r hr using fun x => R.primary (t x)
  let n := univ.sup r
  have he (x : V) : (2^n : ℕ) • t x = 0 := by
    have hm : r x ≤ n := le_sup (f := r) (mem_univ x)
    rw [← Nat.sub_add_cancel hm,pow_add,mul_smul,hr,smul_zero]
  have step (g : G) (hg : (2:ℕ) • ((2^n : ℕ) • g) = 0) : (2^n : ℕ) • g = 0 := by
    obtain ⟨x,hx⟩ := R.spans _ hg
    rw [← hx]
    apply ht
    rw [hx]
    change R.pair.flip (t x) ((2^n : ℕ) • g) = 0
    rw [map_nsmul]
    change (2^n : ℕ) • R.pair g (t x) = 0
    rw [← map_nsmul,he,map_zero]
  have down (m : ℕ) (g : G) (hg : (2^m : ℕ) • g = 0) : (2^n : ℕ) • g = 0 := by
    induction m generalizing g with
    | zero =>
      have hz : g = 0 := by simpa using hg
      rw [hz,smul_zero]
    | succ m ih =>
      rw [pow_succ,mul_smul] at hg
      apply step
      rw [smul_comm]
      exact ih _ hg
  refine ⟨n,fun g => ?_⟩
  obtain ⟨m,hm⟩ := R.primary g
  exact down m g hm

theorem elementary (h : Minimal B) : Elementary G := by
  by_contra hn
  obtain ⟨a,b,ha,hb,hab⟩ := two_doubles R.exponent R.pair R.alt R.faithful hn
  obtain ⟨x,hx⟩ := R.lift_double a ha
  obtain ⟨y,hy⟩ := R.lift_double b hb
  have hx0 : x ≠ 0 := fun he => ha.1 (by rw [← hx,he,Submodule.coe_zero,map_zero])
  have hy0 : y ≠ 0 := fun he => hb.1 (by rw [← hy,he,Submodule.coe_zero,map_zero])
  have hxy : x ≠ y := fun he => hab (by rw [← hx,← hy,he])
  let := Fintype.ofFinite (ker B)
  have hc : ({x,y,0} : Finset (ker B)).card = 3 := by simp [hx0,hy0,hxy]
  have hu := card_le_univ ({x,y,0} : Finset (ker B))
  rw [hc,← Nat.card_eq_fintype_card] at hu
  exact (by omega : ¬ 3 ≤ 2) (hu.trans (minimal_card B h))

theorem radical_iff (h : Minimal B) (x : V) : x ∈ ker B ↔ R.proj x = 0 := by
  constructor
  · intro hx
    apply R.faithful
    intro g
    obtain ⟨y,rfl⟩ := R.spans g (R.elementary h g)
    exact (R.matches_zero x y).mp (DFunLike.congr_fun (mem_ker.mp hx) y)
  intro hx
  exact mem_ker.mpr (LinearMap.ext fun y => (R.matches_zero x y).mpr (by rw [hx,map_zero]; rfl))

theorem projection_kernel_card (h : Minimal B) : Nat.card (AddMonoidHom.ker R.proj) =
    2^(finrank F V % 2) := by
  rw [← show finrank F (ker B) = _ from h,← size]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => (R.radical_iff h x).symm)

theorem identify (h : Minimal B) :
    Nonempty (G ≃+ (Fin (finrank F V - finrank F V % 2) → F)) := by
  let := AddCommGroup.zmodModule (R.elementary h)
  let p := R.proj.toZModLinearMap 2
  have hp : Function.Surjective p := fun g => R.spans g (R.elementary h g)
  let : Finite G := Finite.of_surjective _ hp
  have hk : ker p = ker B := by ext x; exact (R.radical_iff h x).symm
  have hd := p.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr hp,finrank_top,hk,show finrank F (ker B) = _ from h] at hd
  change finrank F G + finrank F V % 2 = finrank F V at hd
  have he : finrank F G = finrank F (Fin (finrank F V - finrank F V % 2) → F) := by
    rw [finrank_pi,Fintype.card_fin]
    omega
  exact ⟨(LinearEquiv.ofFinrankEq _ _ he).toAddEquiv⟩

end Realization
end Nilsson.ShaBase
end
