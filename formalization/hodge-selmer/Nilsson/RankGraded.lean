module

public import Nilsson.RankTraces
public import Nilsson.RankCompression

/-! Composition and action on grades of degree-lowering correspondences. -/
@[expose] public section
noncomputable section
namespace Nilsson.CycleRank.Strings
open Module LinearMap Finset

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] {n : ℕ}
    (S : Strings K E n)

theorem grade_iff {g : ℕ} (x : E) :
    x ∈ S.grade g ↔ ∀ i ≤ n, ∀ a ≤ n-i, i+2*a ≠ g → S.pr i a x = 0 := by
  constructor
  · intro hx i hi a ha he
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,b,u,hj,_,e,rfl⟩ := hy
      exact S.other _ hi _ ha _ hj b (by omega) _
    | zero => rw [map_zero]
    | add x y _ _ hx hy => rw [map_add,hx,hy,zero_add]
    | smul a x _ hx => rw [map_smul,hx,smul_zero]
  intro hx
  rw [← S.total x]
  refine (S.grade g).sum_mem fun i hi => (S.grade g).sum_mem fun a ha => ?_
  have hi := Nat.le_of_lt_succ (mem_range.mp hi)
  have ha := Nat.le_of_lt_succ (mem_range.mp ha)
  by_cases e : i+2*a = g
  · exact S.mem_grade _ _ _ hi ha e
  rw [hx _ hi _ ha e,map_zero]
  exact (S.grade g).zero_mem

theorem lower_act {d : ℕ} {z : End K E} (hz : S.Lowers z d)
    {g : ℕ} {x : E} (hx : x ∈ S.grade (g+2*d)) : z x ∈ S.grade g := by
  rw [S.grade_iff]
  intro i hi a ha e
  rw [← S.total x,map_sum,map_sum]
  refine sum_eq_zero fun j hj => ?_
  rw [map_sum,map_sum]
  refine sum_eq_zero fun b hb => ?_
  have hj := Nat.le_of_lt_succ (mem_range.mp hj)
  have hb := Nat.le_of_lt_succ (mem_range.mp hb)
  by_cases h : j+2*b = g+2*d
  · exact hz _ hi _ ha _ hj _ hb (by omega) _
  rw [(S.grade_iff x).mp hx _ hj _ hb h,map_zero,map_zero,map_zero]

theorem raise_act {g : ℕ} {x : E} (hx : x ∈ S.grade g) : S.L x ∈ S.grade (g+2) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,b,u,hj,hb,e,rfl⟩ := hy
    rw [S.step _ hj]
    by_cases h : b+1 ≤ n-j
    · exact S.mem_grade _ _ _ hj h (by omega)
    rw [S.stop _ hj _ (by omega)]
    exact (S.grade _).zero_mem
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact (S.grade _).add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact (S.grade _).smul_mem _ hx

theorem lower_mul {z w : End K E} (hz : S.Lowers z 1) (hw : S.Lowers w 1) :
    S.Lowers (z * S.L * w) 1 := by
  intro i hi a ha j hj b hb e x
  rw [mul_apply_eq_comp,mul_apply_eq_comp,← S.total (w _),map_sum,map_sum,map_sum]
  refine sum_eq_zero fun m hm => ?_
  rw [map_sum,map_sum,map_sum]
  refine sum_eq_zero fun c hc => ?_
  have hm := Nat.le_of_lt_succ (mem_range.mp hm)
  have hc := Nat.le_of_lt_succ (mem_range.mp hc)
  by_cases h : m+2*c + 2 = j+2*b
  · rw [S.step _ hm]
    by_cases h' : c+1 ≤ n-m
    · exact hz _ hi _ ha _ hm _ h' (by omega) _
    rw [S.stop _ hm _ (by omega),map_zero,map_zero]
  rw [hw _ hm _ hc _ hj _ hb (by omega),map_zero,map_zero,map_zero,map_zero]

end Nilsson.CycleRank.Strings
