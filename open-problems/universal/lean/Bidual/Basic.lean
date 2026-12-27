import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Finite variation tests on triangular arrays

Each scale has a path in a coordinate space. A test may read increments on
disjoint time intervals, choosing the coordinate separately on each one.
An interval starting at zero reads the full coordinate. Later increments
have smaller weight, constant on each scale.
-/
noncomputable section
open Finset
namespace Bidual

@[ext] structure Label where
  m : ℕ
  i : ℕ
  r : ℕ
  pos : Bool
  deriving DecidableEq

abbrev Site := Label × ℕ
abbrev Field := Site → ℝ

def Live (p : Site) : Prop :=
  p.1.m < p.2 ∧ p.1.i < p.2 ∧ p.1.r < p.2

def Valid (x : Field) : Prop := ∀ p, ¬ Live p → x p = 0

def Ends (x : Field) (n : ℕ) : Prop := ∀ p, n < p.2 → x p = 0
def Starts (x : Field) (n : ℕ) : Prop := ∀ p, p.2 ≤ n → x p = 0

variable {x y : Field} {s t : ℕ}

lemma Valid.zero (hx : Valid x) (j : Label) : x (j, 0) = 0 :=
  hx _ (fun h => (Nat.not_lt_zero _) h.1)

lemma Valid.sub (hx : Valid x) (hy : Valid y) : Valid (x - y) := by
  intro p h
  simp [hx p h, hy p h]

lemma Valid.add (hx : Valid x) (hy : Valid y) : Valid (x + y) := by
  intro p h
  simp [hx p h, hy p h]

lemma Valid.smul (hx : Valid x) (r : ℝ) : Valid (r • x) := by
  intro p h
  simp [hx p h]

def radius (m : ℕ) : ℝ := 2 ^ m

lemma radius_pos (m : ℕ) : 0 < radius m := by unfold radius; positivity
lemma one_radius (m : ℕ) : 1 ≤ radius m := one_le_pow₀ (by norm_num)
lemma radius_mono : Monotone radius := pow_right_mono₀ (by norm_num)

@[ext] structure Jump where
  p : Label
  a : ℕ
  b : ℕ
  ab : a < b
  deriving DecidableEq

namespace Jump
def Apart (e f : Jump) : Prop :=
  e.p.m ≠ f.p.m ∨ e.b ≤ f.a ∨ f.b ≤ e.a

lemma Apart.symm {e f : Jump} (h : e.Apart f) : f.Apart e := by
  rcases h with h|h|h
  · exact .inl h.symm
  · exact .inr (.inr h)
  · exact .inr (.inl h)

lemma same (e : Jump) : ¬ e.Apart e := by
  simp [Apart, not_le.mpr e.ab]

def wt (e : Jump) : ℝ := if e.a = 0 then 1 else (radius e.p.m)⁻¹
lemma wt_pos (e : Jump) : 0 < e.wt := by
  unfold wt
  split
  · exact one_pos
  · exact inv_pos.mpr (radius_pos _)

lemma wt_le (e : Jump) : e.wt ≤ 1 := by
  unfold wt
  split
  · exact le_rfl
  · exact inv_le_one_of_one_le₀ (one_radius _)

def diff (e : Jump) (x : Field) : ℝ := e.wt * (x (e.p,e.b) - x (e.p,e.a))

@[simp] lemma diff_add (e : Jump) (x y : Field) :
    e.diff (x + y) = e.diff x + e.diff y := by
  simp only [diff, Pi.add_apply]
  ring

@[simp] lemma diff_sub (e : Jump) (x y : Field) :
    e.diff (x - y) = e.diff x - e.diff y := by
  simp only [diff, Pi.sub_apply]
  ring

@[simp] lemma diff_smul (e : Jump) (c : ℝ) (x : Field) :
    e.diff (c • x) = c * e.diff x := by
  simp only [diff, Pi.smul_apply, smul_eq_mul]
  ring

end Jump

def Good (S : Finset Jump) : Prop := (S : Set Jump).Pairwise Jump.Apart

lemma Good.mono {S T : Finset Jump} (h : Good S) (h' : T ⊆ S) : Good T :=
  Set.Pairwise.mono (show (T : Set Jump) ⊆ S from h') h

lemma Good.image {S : Finset Jump} {f : Jump → Jump}
    (h : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (f a).Apart (f b)) : Good (S.image f) := by
  intro i hi j hj hij
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  exact h a ha b hb (fun he => hij (congrArg f he))

def energy (x : Field) (S : Finset Jump) : ℝ := ∑ e ∈ S, e.diff x ^ 2
def Bound (x : Field) (u : ℝ) : Prop := ∀ S, Good S → energy x S ≤ u

lemma energy_nonneg (x : Field) (S : Finset Jump) : 0 ≤ energy x S :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma energy_image {S : Finset Jump} {f : Jump → Jump}
    (h : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (f a).Apart (f b)) :
    energy x (S.image f) = ∑ e ∈ S, (f e).diff x ^ 2 := by
  apply sum_image
  intro a ha b hb hab
  by_contra hn
  have hh := h a ha b hb hn
  rw [hab] at hh
  exact Jump.same _ hh

lemma Bound.nonneg {u : ℝ} (h : Bound x u) : 0 ≤ u :=
  (energy_nonneg _ ∅).trans (h ∅ (by simp [Good]))

lemma Bound.point {u : ℝ} (h : Bound x u) (hx : Valid x) (p : Site) : x p ^ 2 ≤ u := by
  rcases p with ⟨j, _|n⟩
  · simpa [hx.zero j] using h.nonneg
  let e : Jump := ⟨j,0,n+1,Nat.zero_lt_succ n⟩
  have ht := h {e} (by simp [Good])
  simpa [energy, e, Jump.diff, Jump.wt, hx.zero j] using ht

lemma sqdiff (a b : ℝ) : (a-b)^2 ≤ 2*a^2 + 2*b^2 := by nlinarith [sq_nonneg (a+b)]

lemma energy_sub (x y : Field) (S : Finset Jump) :
    energy (x - y) S ≤ 2 * energy x S + 2 * energy y S := by
  unfold energy
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [Jump.diff_sub]; exact sqdiff _ _

lemma Bound.sub {u v : ℝ} (hx : Bound x u) (hy : Bound y v) :
    Bound (x - y) (2*u + 2*v) := by
  intro S h
  exact (energy_sub x y S).trans (by linarith [hx S h, hy S h])

end Bidual

