module

public import Nilsson.FiniteCycleGrowth

/-!
# Comparing growth over admissible sections

Use separate compact moment estimates for the entire object and
for the common complement. The dimension contribution of the latter
is proved independent of the degree by uniqueness of the logarithmic
limit. Its zero case is included.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle

open Filter
open scoped Topology Classical

def Leading (b : ℕ) (c : ℕ → ℕ) (h : ℕ) : Prop :=
  0 < b ∧ ∃ C : ℝ, 0 < C ∧ Tendsto (ratio b c h) atTop (𝓝 C)

theorem Leading.exponent {b h : ℕ} {c : ℕ → ℕ} (H : Leading b c h) : Exponent b c h := by
  obtain ⟨hb,C,hC,ht⟩ := H
  exact logarithm hb hC ht

/-- The common complementary object is recorded through its Betti
number and its invariant ranks for every tensor power. -/
structure Moments {X : Type*} (F : Family X) where
  b : X → ℕ → ℕ
  c : X → ℕ → ℕ → ℕ
  h : X → ℕ → ℕ
  q : X → ℕ → ℕ
  bQ : X → ℕ
  cQ : X → ℕ → ℕ
  full : ∀ x, 2 ≤ F.dim x → ∀ d, F.Admissible x d → Leading (b x d) (c x d) (h x d)
  part : ∀ x, 2 ≤ F.dim x → ∀ d, F.Admissible x d →
    (bQ x = 0 ∧ q x d = 0) ∨ Leading (bQ x) (cQ x) (q x d)
  last : ∀ x, 2 ≤ F.dim x → ∀ d, F.Admissible x d →
    (h x d:ℝ) = g (F.dim x-1) ((F.v x d:ℝ)+F.s x) + q x d
  defect : ∀ x, 2 ≤ F.dim x → ∀ d, F.Admissible x d → (F.B x ↔ F.s x = 0)

namespace Moments

variable {X : Type*} {F : Family X} (M : Moments F)

theorem common (x : X) (hx : 2 ≤ F.dim x) (d e : ℕ)
    (hd : F.Admissible x d) (he : F.Admissible x e) : M.q x d = M.q x e := by
  rcases M.part x hx d hd with hd'|hd' <;> rcases M.part x hx e he with he'|he'
  · exact hd'.2.trans he'.2.symm
  · exact False.elim (he'.1.ne' hd'.1)
  · exact False.elim (hd'.1.ne' he'.1)
  have hh : (M.q x d:ℝ) = M.q x e := tendsto_nhds_unique hd'.exponent he'.exponent
  exact_mod_cast hh

def constant (x : X) : ℕ :=
  if h : ∃ d, F.Admissible x d then M.q x h.choose else 0

theorem answer (x : X) (hx : 2 ≤ F.dim x) (d : ℕ) (hd : F.Admissible x d) :
    Exponent (M.b x d) (M.c x d) (g (F.dim x-1) ((F.v x d:ℝ)+F.s x) + M.constant x) := by
  have he : ∃ e, F.Admissible x e := ⟨d,hd⟩
  rw [constant,dite_eq_left he,M.common x hx _ _ he.choose_spec hd,← M.last x hx d hd]
  exact (M.full x hx d hd).exponent

theorem recover (x : X) (hx : 2 ≤ F.dim x) (d e : ℕ) (hd : F.Admissible x d)
    (he : F.Admissible x e) (hw : F.v x e ≠ F.v x d) (D E : ℝ)
    (hD : Exponent (M.b x d) (M.c x d) D) (hE : Exponent (M.b x e) (M.c x e) E) :
    (F.s x:ℝ) = (E-D-g (F.dim x-1) (F.v x e)+g (F.dim x-1) (F.v x d)) /
      ((F.v x e:ℝ)-F.v x d) :=
  diff (by exact_mod_cast hw) (tendsto_nhds_unique hD (M.answer x hx d hd))
    (tendsto_nhds_unique hE (M.answer x hx e he))

theorem limit (x : X) (hx : 2 ≤ F.dim x) {l : Filter ℕ}
    (hv : Tendsto (F.v x) l atTop) (ha : ∀ᶠ d in l, F.Admissible x d)
    (D : ℕ → ℝ) (hD : ∀ᶠ d in l, Exponent (M.b x d) (M.c x d) (D d)) :
    Tendsto (fun d => (D d - g (F.dim x-1) (F.v x d))/F.v x d) l (𝓝 (F.s x:ℝ)) := by
  apply test _ (M.constant x) _ (tendsto_natCast_atTop_atTop.comp hv)
  filter_upwards [ha,hD] with d hd hD'
  exact tendsto_nhds_unique hD' (M.answer x hx d hd)

/-- The hypothesis in Corollary univ specifies the exponent via the
actual logarithmic limit. There is no admissibility clause. -/
def SmallGrowth : Prop := ∀ x, 2 ≤ F.dim x → ∀ n : ℕ, ∃ d ≥ n, ∃ D : ℝ,
  Exponent (M.b x d) (M.c x d) D ∧ D - g (F.dim x-1) (F.v x d) < F.v x d

theorem universal (growth : ∀ x, 2 ≤ F.dim x → Tendsto (F.v x) atTop atTop) :
    (∀ x, F.B x) ↔ M.SmallGrowth := by
  constructor
  · intro h x hx n
    obtain ⟨d,hd,hv⟩ := ((eventually_ge_atTop (max 3 n)).and
      ((growth x hx).eventually (eventually_gt_atTop (max (max 8 (F.u x+2)) (M.constant x))))).exists
    have ha : F.Admissible x d := ⟨⟨by omega,by omega⟩,h _⟩
    refine ⟨d,by omega,_,M.answer x hx d ha,?_⟩
    rw [(M.defect x hx d ha).mp (h x),Nat.cast_zero,add_zero,add_sub_cancel_left]
    exact_mod_cast (show M.constant x < F.v x d by omega)
  intro h
  apply F.induction
  intro x hx hy
  obtain ⟨n,hn⟩ := eventually_atTop.1
    ((growth x hx).eventually (eventually_gt_atTop (max 8 (F.u x+2))))
  obtain ⟨d,hd,D,hD,hs⟩ := h x hx (max n 3)
  have ha : F.Admissible x d := ⟨⟨by omega,hn d (by omega)⟩,hy d (by omega)⟩
  rw [tendsto_nhds_unique hD (M.answer x hx d ha)] at hs
  exact (M.defect x hx d ha).mpr (small _ hs)

end Moments
end Nilsson.FiniteCycle

#print axioms Nilsson.FiniteCycle.Moments.answer
#print axioms Nilsson.FiniteCycle.Moments.recover
#print axioms Nilsson.FiniteCycle.Moments.limit
#print axioms Nilsson.FiniteCycle.Moments.universal
