module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Positivity

/-!
# Independent affine boxes in a dense set

The quantitative density and independence step in the proof of
`lem:ramsey` from §7.2 of selmer-patterns/selmer.tex.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Box

open Finset
open scoped BigOperators Classical

variable {E G I J : Type*}

def hit (P : Prop) : ℝ := if P then 1 else 0

def density [Fintype G] (P : G → Prop) : ℝ := 𝔼 z, hit (P z)

lemma hit_nonneg (P : Prop) : 0 ≤ hit P := by unfold hit; split <;> simp

lemma density_nonneg [Fintype G] (P : G → Prop) : 0 ≤ density P :=
  expect_nonneg fun _ _ => hit_nonneg _

private lemma translate [Fintype G] [AddCommGroup G] (f : G → ℝ) (y : G) :
    (𝔼 z, f (z+y)) = 𝔼 z, f z :=
  Fintype.expect_equiv (Equiv.addRight y) _ _ (fun _ => rfl)

private lemma power_mean [Fintype G] [Nonempty G] (f : G → ℝ) (n : ℕ) :
    (𝔼 x, f x) ^ (2^n) ≤ 𝔼 x, (f x) ^ (2^n) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have h : (𝔼 x, f x) ^ 2 ≤ 𝔼 x, (f x)^2 := by
      simpa only [mul_one, one_pow, Fintype.expect_const] using
        expect_mul_sq_le_sq_mul_sq univ f (fun _ => 1)
    simp_rw [pow_succ', pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) h _).trans (ih (fun x => (f x)^2))

/-- Uniform averaging over a tuple, split off the first increment. -/
private lemma expect_cons [Fintype E] {n : ℕ} (f : (Fin (n+1) → E) → ℝ) :
    (𝔼 v, f v) = 𝔼 y, 𝔼 v : Fin n → E, f (Fin.cons y v) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => E)
  have h := Fintype.expect_equiv e (fun p => f (e p)) f (fun _ => rfl)
  rw [← h, ← univ_product_univ, expect_product]
  rfl

variable [AddCommGroup E] [AddCommGroup G]

def cut (P : G → Prop) (h : G) (z : G) : Prop := P z ∧ P (z+h)

/-- The shifts may be sampled through any additive homomorphism, including
the two coordinate inclusions. No assumption on the fibers of P is needed. -/
theorem density_cut [Fintype E] [Fintype G] (P : G → Prop) (ρ : E →+ G) :
    density P ^ 2 ≤ 𝔼 t, density (cut P (ρ t)) := by
  let f := fun z => hit (P z)
  let g := fun z => 𝔼 t, f (z + ρ t)
  have hmean : (𝔼 z, g z) = density P := by
    unfold g
    rw [expect_comm]
    simp_rw [translate, Fintype.expect_const]
    rfl
  have inv (z : G) (t : E) : g (z+ρ t) = g z := by
    unfold g
    apply Fintype.expect_equiv (Equiv.addLeft t)
    intro x
    change f (z+ρ t+ρ x) = f (z+ρ (t+x))
    rw [map_add, add_assoc]
  have hsq : (𝔼 z, g z ^ 2) = 𝔼 z, f z * g z := by
    calc
      _ = 𝔼 z, 𝔼 t, f (z+ρ t) * g (z+ρ t) := by
        simp_rw [inv, ← expect_mul, sq]; rfl
      _ = _ := by
        rw [expect_comm]
        have h (t : E) := translate (fun z => f z * g z) (ρ t)
        simp_rw [h, Fintype.expect_const]
  have h := power_mean g 1
  rw [pow_one, hmean, hsq] at h
  apply h.trans_eq
  rw [show (𝔼 z, f z * g z) = 𝔼 z, 𝔼 t, f z * f (z+ρ t) from by
    simp_rw [← mul_expect]; rfl, expect_comm]
  apply expect_congr rfl
  intro t _
  apply expect_congr rfl
  intro z _
  by_cases hz : P z <;> simp [f, hit, cut, hz]

variable [Module (ZMod 2) G]

/-- Every binary combination of the selected shifts lands in P. -/
def corners {n : ℕ} (P : G → Prop) (ρ : Fin n → E →+ G) (v : Fin n → E) (z : G) : Prop :=
  ∀ c : Fin n → ZMod 2, P (z + ∑ i, c i • (ρ i) (v i))

lemma corners_cons {n : ℕ} (P : G → Prop) (ρ : Fin (n+1) → E →+ G)
    (t : E) (v : Fin n → E) :
    corners P ρ (Fin.cons t v) = corners (cut P (ρ 0 t)) (Fin.tail ρ) v := by
  funext z
  apply propext
  constructor
  · intro h c
    have h₀ := h (Fin.cons 0 c)
    have h₁ := h (Fin.cons 1 c)
    rw [Fin.sum_univ_succ] at h₀ h₁
    simp only [Fin.cons_zero, Fin.cons_succ, one_smul, zero_smul, zero_add] at h₀ h₁
    exact ⟨h₀, by simpa only [Fin.tail, add_assoc, add_comm (ρ 0 t)] using h₁⟩
  · intro h c
    obtain ⟨h₀,h₁⟩ := h (Fin.tail c)
    rw [Fin.sum_univ_succ]
    have hc : c 0 = 0 ∨ c 0 = 1 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) _
    rcases hc with h | h
    · simpa only [Fin.tail, Fin.cons_zero, Fin.cons_succ, h, zero_smul, zero_add] using h₀
    · simpa only [Fin.tail, Fin.cons_zero, Fin.cons_succ, h, one_smul, add_assoc,
        add_comm (ρ 0 t)] using h₁

/-- Iterated density lower bound for all 2^n corners in arbitrary
prescribed additive directions, with independent uniform increments. -/
theorem density_corners [Fintype E] [Fintype G] (P : G → Prop)
    (n : ℕ) (ρ : Fin n → E →+ G) :
    density P ^ (2^n) ≤ 𝔼 v, density (corners P ρ v) := by
  induction n generalizing P with
  | zero =>
    have h (v : Fin 0 → E) : corners P ρ v = P := by funext z; simp [corners]
    simp only [h, Fintype.expect_const, pow_zero, pow_one, le_refl]
  | succ n ih =>
    rw [expect_cons, pow_succ', pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg _) (density_cut P (ρ 0)) _).trans ?_
    apply (power_mean _ n).trans
    apply expect_le_expect
    intro t _
    simp_rw [corners_cons]
    exact ih _ _

section Independence
variable [Module (ZMod 2) E] [Fintype I] [Fintype J] [DecidableEq I] [Fintype E]

private def relation (u : J → E) (c : J ⊕ I → ZMod 2) (v : I → E) : Prop :=
  (∃ i, c (Sum.inr i) = 1) ∧ (∑ j, c j • Sum.elim u v j) = 0

/-- A fixed relation involving at least one random vector has probability
1/|E|, by translating one coordinate. -/
private lemma relation_bound (u : J → E) (c : J ⊕ I → ZMod 2) :
    density (relation u c) ≤ 1 / Fintype.card E := by
  by_cases h : ∃ i, c (Sum.inr i) = 1
  · obtain ⟨i, hi⟩ := h
    let f (v : I → E) := ∑ j, c j • Sum.elim u v j
    have hu (v : I → E) (t : E) : f (v + Pi.single i t) = f v + t := by
      unfold f
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, smul_add, sum_add_distrib, add_assoc]
      rw [sum_eq_single i (f := fun a => c (Sum.inr a) • (Pi.single i t : I → E) a)]
      · simp [hi]
      · intro b _ hb
        simp [hb]
      · simp
    have step (v : I → E) : (𝔼 t : E, hit (relation u c (v + (Pi.single i t : I → E)))) =
        1 / (Fintype.card E : ℝ) := by
      have hh : ∃ j, c (Sum.inr j) = 1 := ⟨i,hi⟩
      change (𝔼 t : E, hit ((∃ j, c (Sum.inr j) = 1) ∧ f (v + (Pi.single i t : I → E)) = 0)) = _
      rw [Fintype.expect_eq_sum_div_card]
      simp only [hit, hh, true_and, hu, add_eq_zero_iff_neg_eq]
      simp
    have ht (t : E) := translate (fun v => hit (relation u c v)) (Pi.single i t : I → E)
    unfold density
    apply le_of_eq
    calc
      _ = 𝔼 t : E, 𝔼 v : I → E, hit (relation u c (v + (Pi.single i t : I → E))) := by
        simp_rw [ht, Fintype.expect_const]
      _ = 1 / (Fintype.card E : ℝ) := by rw [expect_comm]; simp_rw [step, Fintype.expect_const]
  · simp [density, relation, h, hit]

/-- A quantitative union bound, including arbitrary independent vectors
that were fixed before the random tuple was chosen. -/
theorem dependent_bound (u : J → E) (hu : LinearIndependent (ZMod 2) u) :
    density (fun v : I → E => ¬ LinearIndependent (ZMod 2) (Sum.elim u v)) ≤
      (2:ℝ)^(Fintype.card J + Fintype.card I) / Fintype.card E := by
  have point (v : I → E) : hit (¬ LinearIndependent (ZMod 2) (Sum.elim u v)) ≤
      ∑ c : J ⊕ I → ZMod 2, hit (relation u c v) := by
    by_cases h : LinearIndependent (ZMod 2) (Sum.elim u v)
    · rw [hit, ite_eq_right (not_not.mpr h)]
      exact sum_nonneg fun _ _ => hit_nonneg _
    rw [hit, ite_eq_left h]
    rw [Fintype.linearIndependent_iff] at h
    push Not at h
    obtain ⟨c, hc, j, hj⟩ := h
    have hv : ∃ i, c (Sum.inr i) = 1 := by
      by_contra! hno
      have hz (i : I) : c (Sum.inr i) = 0 :=
        ((by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) _).resolve_right (hno i)
      rw [Fintype.sum_sum_type] at hc
      simp only [Sum.elim_inl, Sum.elim_inr, hz, zero_smul, sum_const_zero, add_zero] at hc
      have h' := Fintype.linearIndependent_iff.mp hu (fun i => c (Sum.inl i)) hc
      rcases j with i|i
      · exact hj (h' i)
      · exact hj (hz i)
    have hrel : relation u c v := ⟨hv, hc⟩
    exact (show 1 ≤ hit (relation u c v) by simp [hit, hrel]).trans
      (single_le_sum (f := fun a => hit (relation u a v)) (fun _ _ => hit_nonneg _) (mem_univ c))
  apply (expect_le_expect (s := univ) (fun v _ => point v)).trans
  rw [expect_sum_comm]
  apply (sum_le_sum (fun c _ => relation_bound u c)).trans
  rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_sum, ZMod.card]
  simp [div_eq_mul_inv]

/-- Every event denser than this union bound contains an independent tuple. -/
theorem choose_independent (u : J → E) (hu : LinearIndependent (ZMod 2) u)
    (Q : (I → E) → Prop)
    (h : (2:ℝ)^(Fintype.card J + Fintype.card I) / Fintype.card E < density Q) :
    ∃ v, Q v ∧ LinearIndependent (ZMod 2) (Sum.elim u v) := by
  by_contra! hno
  apply h.not_ge
  refine le_trans ?_ (dependent_bound (I := I) u hu)
  apply expect_le_expect
  intro v _
  by_cases hv : Q v
  · simp [hit, hv, hno v hv]
  · rw [hit, ite_eq_right hv]
    exact hit_nonneg _

end Independence

section Product
variable [Module (ZMod 2) E] [Fintype E] [Fintype J]

/-- Package two independently sampled anchors and n independent shifts
as one random tuple, so dependence of the entire family is controlled. -/
def anchored (P : E × E → Prop) {n : ℕ} (ρ : Fin n → E →+ E × E)
    (v : Fin (n+2) → E) : Prop :=
  corners P ρ (Fin.tail (Fin.tail v)) (v 0, Fin.tail v 0)

theorem density_anchored (P : E × E → Prop) {n : ℕ} (ρ : Fin n → E →+ E × E) :
    density P ^ (2^n) ≤ density (anchored P ρ) := by
  apply (density_corners P n ρ).trans_eq
  unfold density
  rw [expect_cons]
  simp_rw [expect_cons (n := n)]
  simp only [anchored, Fin.tail_cons, Fin.cons_zero]
  have h (f : E × E → ℝ) : (𝔼 z, f z) = 𝔼 x, 𝔼 y, f (x,y) := by
    rw [← univ_product_univ, expect_product]
  simp_rw [h]
  rw [expect_comm]
  apply expect_congr rfl
  intro x _
  rw [expect_comm]

/-- Any prescribed list of n independent random shifts works. The
condition is quantitative and the fixed family may be empty. -/
theorem anchored_independent (u : J → E) (hu : LinearIndependent (ZMod 2) u)
    (P : E × E → Prop) {n : ℕ} (ρ : Fin n → E →+ E × E)
    (h : (2:ℝ)^(Fintype.card J + (n+2)) / Fintype.card E < density P ^ (2^n)) :
    ∃ (x y : E) (v : Fin n → E), corners P ρ v (x,y) ∧
      LinearIndependent (ZMod 2) (Sum.elim u (Fin.cons x (Fin.cons y v))) := by
  have h' := h.trans_le (density_anchored P ρ)
  obtain ⟨v,hv,hi⟩ := choose_independent u hu (anchored P ρ)
    (by simpa only [Fintype.card_fin] using h')
  refine ⟨v 0, Fin.tail v 0, Fin.tail (Fin.tail v), hv, ?_⟩
  rw [Fin.cons_self_tail, Fin.cons_self_tail]
  exact hi

/-- The affine product of the manuscript. All binary combinations in
both blocks are tested. The independent family contains the fixed
vectors, the two anchors and all the directions together. -/
theorem independent_box (u : J → E) (hu : LinearIndependent (ZMod 2) u)
    (P : E × E → Prop) (L : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (hp : δ ≤ density P)
    (hsize : (2:ℝ)^(Fintype.card J + (2*L+2)) / Fintype.card E < δ ^ (2^(2*L))) :
    ∃ (x y : E) (X Y : Fin L → E),
      LinearIndependent (ZMod 2) (Sum.elim u (Fin.cons x (Fin.cons y (Fin.append X Y)))) ∧
      ∀ a b : Fin L → ZMod 2, P (x + ∑ i, a i • X i, y + ∑ i, b i • Y i) := by
  let ρ := Fin.append (fun _ : Fin L => AddMonoidHom.inl E E)
    (fun _ : Fin L => AddMonoidHom.inr E E)
  rw [two_mul] at hsize
  obtain ⟨x, y, v, hv, hi⟩ := anchored_independent u hu P ρ
    (hsize.trans_le (pow_le_pow_left₀ hδ hp _))
  refine ⟨x, y, (fun i => v (Fin.castAdd L i)), (fun i => v (Fin.natAdd L i)), ?_, ?_⟩
  · rw [Fin.append_castAdd_natAdd]
    exact hi
  · intro a b
    have hc := hv (Fin.append a b)
    rw [Fin.sum_univ_add] at hc
    convert hc using 1
    apply Prod.ext
    all_goals simp only [ρ, Fin.append_left, Fin.append_right]
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum]

end Product
end Nilsson.Box
