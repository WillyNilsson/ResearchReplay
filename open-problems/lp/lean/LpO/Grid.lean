import LpO.Output

/-!
# A finite box version of directional smoothing
Instead of periodic half-turns we compare opposite faces of a box.
-/
noncomputable section
open Finset Filter
open scoped ENNReal
namespace LpO

abbrev Site (k : ℕ) := Fin k → ℕ
abbrev Box (k m : ℕ) := Fin k → Fin m

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {k m : ℕ}
abbrev loc (x : Box k m) : Site k := fun i ↦ x i

def corner (x : Box k m) (e : Bits k) : Site k :=
  fun i ↦ (x i : ℕ) + (e i).toNat

def path (G : Site k → Seq p) (x : Box k m) (i : Fin k) (t : ℕ) :=
  mean fun e ↦ G (Function.update (corner x e) i t)

theorem path_half (G : Site k → Seq p) (x : Box k m) (i : Fin k) (b : Bool) :
    path G x i ((x i : ℕ) + b.toNat) = half (fun e ↦ G (corner x e)) i b := by
  apply congrArg (mean (A := Bits k))
  funext e
  apply congrArg G
  funext j
  by_cases hh : j = i
  · subst j; simp [corner]
  · simp [corner,hh]

theorem path_update (G : Site k → Seq p) (x : Box k m) (i : Fin k)
    (a : Fin m) (t : ℕ) :
    path G (Function.update x i a) i t = path G x i t := by
  apply congrArg (mean (A := Bits k))
  funext e
  apply congrArg G
  funext j
  by_cases hh : j = i
  · subst j; simp
  · simp [corner,hh]

structure Grid (G : Site k → Seq p) (m : ℕ) (C R : ℝ) : Prop where
  bound : ∀ x : Box k m, ∀ e, ‖G (corner x e)‖ ^ p.toReal ≤ R
  step : ∀ x : Box k m, ∀ e, dist (G (corner x e)) (G (loc x)) ≤ C
  high : ∀ (x : Box k m) (i : Fin k) (e : Bits k) (t : ℕ), t ≤ m →
    dist (G (Function.update (corner x e) i t)) (G (Function.update (loc x) i t)) ≤ C
  far : ∀ (x : Box k m) (i : Fin k),
    2*C+1 < dist (G (Function.update (loc x) i m)) (G (Function.update (loc x) i 0))

variable {G : Site k → Seq p} {C R d : ℝ}

theorem Grid.ends (h : Grid G m C R) (x : Box k m) (i : Fin k) :
    1 < dist (path G x i m) (path G x i 0) := by
  let z := fun t ↦ G (Function.update (loc x) i t)
  have he (t : ℕ) (ht : t ≤ m) : dist (path G x i t) (z t) ≤ C :=
    mean_near (fun e ↦ h.high x i e t ht)
  have hf : 2*C+1 < dist (z m) (z 0) := h.far x i
  have hh := dist_triangle (z m) (path G x i m) (z 0)
  rw [dist_comm (z m) (path G x i m)] at hh
  linarith [he m le_rfl,he 0 (Nat.zero_le _),dist_triangle (path G x i m) (path G x i 0) (z 0)]

def edge (G : Site k → Seq p) (s : Finset ℕ) (x : Box k m) (i : Fin k) :=
  inc p s (path G x i ((x i : ℕ)+1)) (path G x i (x i))

theorem Grid.local_bound (h : Grid G m C R) (hp : 2 ≤ p.toReal) (hd : 0 < d)
    (x : Box k m) (s : Finset ℕ) :
    ∑ i, edge G s x i ≤ factor p.toReal * (R / d^2 + d^(p.toReal-2)*C^p.toReal) := by
  have ht := local_output (g := fun e ↦ G (corner x e)) hp hd (h.bound x) (h.step x) s
  simpa only [← path_half, Bool.toNat_true,Bool.toNat_false,Nat.add_zero,edge] using ht

theorem path_energy (hp : 2 ≤ p.toReal) (z : ℕ → Seq p) (s : Finset ℕ) (m : ℕ) :
    ∑ j ∈ s, |z m j - z 0 j|^p.toReal ≤
      (2:ℝ)^p.toReal * m * ∑ t : Fin m, inc p s (z ((t:ℕ)+1)) (z t) := by
  unfold inc
  rw [Finset.sum_comm (s := univ),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  let u := fun t ↦ maz p.toReal (z t j)
  have ht := sum_mul_sq_le_sq_mul_sq (range m) (fun _ ↦ (1:ℝ)) (fun t ↦ u (t+1) - u t)
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,sum_range_sub] at ht
  apply (maz_lower hp _ _).trans
  rw [mul_assoc,Fin.sum_univ_eq_sum_range
    (fun t ↦ (maz p.toReal (z (t+1) j)-maz p.toReal (z t j))^2)]
  exact mul_le_mul_of_nonneg_left ht (by positivity)


theorem sum_axis (i : Fin k) (f : Box k m → ℝ) :
    ∑ x : Box k m, ∑ t : Fin m, f (Function.update x i t) =
       (m : ℝ) * ∑ x, f x := by
  let e := fun a : Box k m × Fin m ↦ (Function.update a.1 i a.2, a.1 i)
  have he : Function.Involutive e := by
    rintro ⟨x,t⟩
    simp [e]
  have hh := Equiv.sum_comp he.toPerm (fun a ↦ f a.1)
  change ∑ a : Box k m × Fin m, f (Function.update a.1 i a.2) = ∑ a : Box k m × Fin m, f a.1 at hh
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (fun a : Box k m × Fin m ↦ f a.1)] at hh
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] using hh

theorem Grid.trunc (h : Grid G m C R) (hp : 2 ≤ p.toReal) :
    ∃ s : Finset ℕ, ∀ (x : Box k m) (i : Fin k),
      1 < ∑ j ∈ s, |path G x i m j - path G x i 0 j|^p.toReal := by
  suffices ∀ᶠ s in (atTop : Filter (Finset ℕ)), ∀ (x : Box k m) (i : Fin k),
      1 < ∑ j ∈ s, |path G x i m j - path G x i 0 j|^p.toReal from this.exists
  apply eventually_all.mpr
  intro x
  apply eventually_all.mpr
  intro i
  have hp' : 0 < p.toReal := by linarith
  have h₁ : 1 < en (path G x i m) (path G x i 0) := by
    rw [en,← dist_eq_norm]
    exact Real.one_lt_rpow (h.ends x i) hp'
  exact (en_sum hp' _ _).eventually_const_lt h₁

theorem Grid.estimate (h : Grid G m C R) (hp : 2 ≤ p.toReal) (hm : 0 < m) (hd : 0 < d) :
    (k : ℝ) ≤ (2:ℝ)^p.toReal * (m:ℝ)^2 * factor p.toReal *
      (R / d^2 + d^(p.toReal-2)*C^p.toReal) := by
  letI : NeZero m := ⟨hm.ne'⟩
  let A := (2:ℝ)^p.toReal
  let B := factor p.toReal * (R / d^2 + d^(p.toReal-2)*C^p.toReal)
  obtain ⟨s,hs⟩ := h.trunc hp
  have hh (i : Fin k) :
      1 ≤ A * (m:ℝ)^2 * av (fun x : Box k m ↦ edge G s x i) := by
    have hu (x : Box k m) :
        1 ≤ A * m * ∑ t : Fin m, edge G s (Function.update x i t) i := by
      apply ((hs x i).le.trans (path_energy hp (path G x i) s m)).trans
      simp only [edge,path_update,Function.update_self]
      exact le_rfl
    have ht := av.mono hu
    rw [av.const,av.left] at ht
    unfold av at ht ⊢
    rw [sum_axis i (fun x ↦ edge G s x i)] at ht
    convert ht using 1
    ring
  have hsum : (k : ℝ) ≤ A * (m:ℝ)^2 * av (fun x : Box k m ↦ ∑ i, edge G s x i) := by
    rw [av.sum,Finset.mul_sum]
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using
      (sum_le_sum (s := univ) (fun i _ ↦ hh i))
  have hl : av (fun x : Box k m ↦ ∑ i, edge G s x i) ≤ B :=
    av.le fun x ↦ h.local_bound hp hd x s
  rw [mul_assoc (2^p.toReal * (m:ℝ)^2)]
  exact hsum.trans (mul_le_mul_of_nonneg_left hl (by unfold A; positivity))

end LpO
