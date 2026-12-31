module

public import Nilsson.RankInduction

/-! The inverse of each hard Lefschetz map on its entire graded space. -/
@[expose] public section
noncomputable section
namespace Nilsson.CycleRank.Strings
open Module LinearMap Finset

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] {n : ℕ}
    (S : Strings K E n)

/-- A graded piece defined from the ordinary primitive decomposition. -/
def grade (g : ℕ) : Submodule K E :=
  Submodule.span K {x | ∃ (i a : ℕ) (u : S.root i), i ≤ n ∧ a ≤ n-i ∧ i+2*a = g ∧
    S.inc i a u = x}

theorem mem_grade (i a : ℕ) (u : S.root i) (hi : i ≤ n) (ha : a ≤ n-i)
    {g : ℕ} (e : i+2*a = g) : S.inc i a u ∈ S.grade g :=
  Submodule.subset_span ⟨i,a,u,hi,ha,e,rfl⟩

theorem on_grade {g g' : ℕ} {f z : End K E}
    (h : ∀ i ≤ n, ∀ a ≤ n-i, i+2*a = g → ∀ u, f (S.inc i a u) ∈ S.grade g' ∧
      z (f (S.inc i a u)) = S.inc i a u)
    (x : E) (hx : x ∈ S.grade g) : f x ∈ S.grade g' ∧ z (f x) = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,a,u,hi,ha,e,rfl⟩ := hx
    exact h i hi a ha e u
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add,map_add,hx.2,hy.2]
    exact ⟨(S.grade g').add_mem hx.1 hy.1,rfl⟩
  | smul a x _ hx =>
    rw [map_smul,map_smul,hx.2]
    exact ⟨(S.grade g').smul_mem _ hx.1,rfl⟩

theorem inverse_inc {h i b : ℕ} (hh : h ≤ n) (hi : i ≤ n) (hb : b ≤ n-i)
    (e : i+2*b = 2*n-h) (u : S.root i) :
    S.inverse h (S.inc i b u) = S.inc i ((h-i)/2) u := by
  rw [inverse,LinearMap.sum_apply,sum_eq_single_of_mem i (mem_range.mpr (by omega))]
  · rw [ite_eq_left (by omega : (h-i)%2 = 0),unit,comp_apply,
      show n-i-(h-i)/2 = b by omega,S.same _ hi _ hb]
  intro j hj ne
  have := mem_range.mp hj
  split
  · rw [unit,comp_apply,S.other _ (by omega) _ (by omega) _ hi b (Or.inl ne),map_zero]
  rfl

def Inverts (h : ℕ) (z : End K E) : Prop :=
  (∀ x ∈ S.grade h, (S.L^(n-h)) x ∈ S.grade (2*n-h) ∧ z ((S.L^(n-h)) x) = x) ∧
  (∀ x ∈ S.grade (2*n-h), z x ∈ S.grade h ∧ (S.L^(n-h)) (z x) = x)

theorem inverts (h : ℕ) (hh : h ≤ n) : S.Inverts h (S.inverse h) := by
  constructor
  · apply S.on_grade
    intro i hi a ha e u
    rw [S.powers _ hi]
    refine ⟨S.mem_grade _ _ _ hi (by omega) (by omega),?_⟩
    rw [S.inverse_inc hh hi (by omega) (by omega),show (h-i)/2 = a by omega]
  apply S.on_grade
  intro i hi b hb e u
  rw [S.inverse_inc hh hi hb e]
  refine ⟨S.mem_grade _ _ _ hi (by omega) (by omega),?_⟩
  rw [S.powers _ hi,show (h-i)/2+(n-h) = b by omega]

theorem inverse_lowers (h : ℕ) (hh : h ≤ n) : S.Lowers (S.inverse h) (n-h) := by
  intro i hi a ha j hj b hb e x
  rw [inverse,LinearMap.sum_apply,map_sum]
  apply sum_eq_zero
  intro m hm
  have := mem_range.mp hm
  split
  · rw [unit,comp_apply]
    by_cases he : m = j ∧ n-m-(h-m)/2 = b
    · exact S.other _ hi _ ha _ (by omega) _ (by omega) _
    rw [S.other _ (by omega) _ (by omega) _ hj _ (not_and_or.mp he),map_zero,map_zero]
  rw [LinearMap.zero_apply,map_zero]

theorem one_lowers : S.Lowers 1 0 := by
  intro i hi a ha j hj b hb e x
  rw [one_apply_eq_self]
  exact S.other _ hi _ ha _ hj _ (by omega) _

/-- Algebraicity of all inverse Lefschetz maps. -/
def B [CharZero K] [Module ℚ E] [IsScalarTower ℚ K E] (A : Subalgebra ℚ (End K E)) : Prop :=
  ∀ h ≤ n, ∃ z ∈ A, S.Lowers z (n-h) ∧ S.Inverts h z

theorem algebraic [CharZero K] [Module ℚ E] [IsScalarTower ℚ K E]
    (A : Subalgebra ℚ (End K E)) (hL : S.L ∈ A) (step : S.Steps A hL) : S.B A := by
  intro h hh
  rcases hh.eq_or_lt with rfl|hlt
  · refine ⟨1,A.one_mem,by rw [Nat.sub_self]; exact S.one_lowers,?_⟩
    simp [Inverts,show 2*h-h = h by omega]
  exact ⟨S.inverse h,S.inverse_mem A hL step h hlt,S.inverse_lowers h hh,S.inverts h hh⟩

theorem algebraic_iff [CharZero K] [Module ℚ E] [IsScalarTower ℚ K E]
    (A : Subalgebra ℚ (End K E)) (hL : S.L ∈ A) : S.B A ↔ S.Steps A hL := by
  refine ⟨?_,S.algebraic A hL⟩
  intro h i hi hr
  obtain ⟨z,hz,hl,he⟩ := h i hi.le
  rw [S.action_iff A hL i hi.le hr]
  refine ⟨z,hz,hl,?_⟩
  ext x
  have ht := (he.1 _ (S.mem_grade i 0 x hi.le (Nat.zero_le _) (by simp))).2
  rw [S.powers _ hi.le,zero_add] at ht
  rw [acts,comp_apply,comp_apply,ht,S.same _ hi.le _ (Nat.zero_le _)]
  rfl

end Nilsson.CycleRank.Strings
