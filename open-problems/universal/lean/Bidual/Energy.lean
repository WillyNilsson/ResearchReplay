import Bidual.Cut

/-!
# Small variations on tails

After removing finitely many scales and an initial time interval, the
remaining energy can be made arbitrarily small. For the finitely many
retained scales we can then take a later time to control increments which
start at zero and end far out.
-/
noncomputable section
open Finset
namespace Bidual

variable {x y : Field} {u v : ℝ} {M T : ℕ}

def Tail (x : Field) (n : ℕ) (u : ℝ) : Prop :=
  ∀ S : Finset Jump, Good S → (∀ e ∈ S, n < e.p.m ∨ n ≤ e.a) → energy x S ≤ u

lemma Bound.tail (hb : Bound x u) {ε : ℝ} (hε : 0 < ε) : ∃ n, Tail x n ε := by
  let A := {a : ℝ | ∃ S : Finset Jump, Good S ∧ energy x S = a}
  have ha : A.Nonempty := ⟨_,∅,by simp [Good],rfl⟩
  have hd : BddAbove A := ⟨u,by rintro _ ⟨S,hs,rfl⟩; exact hb S hs⟩
  obtain ⟨_,⟨S,hs,rfl⟩,hS⟩ := exists_lt_of_lt_csSup ha (sub_lt_self (sSup A) hε)
  let n := S.sup fun e => max e.b e.p.m
  refine ⟨n,?_⟩
  intro V hv hv'
  have cross (e : Jump) (he : e ∈ S) (f : Jump) (hf : f ∈ V) : e.Apart f := by
    have hu : max e.b e.p.m ≤ n := le_sup (f := fun a => max a.b a.p.m) he
    rcases hv' f hf with h|h
    · exact .inl (by omega)
    · exact .inr (.inl (by omega))
  have hs' : Good (S ∪ V) := by
    intro e he f hf hne
    rcases mem_union.mp he with he|he <;> rcases mem_union.mp hf with hf|hf
    · exact hs he hf hne
    · exact cross e he f hf
    · exact (cross f hf e he).symm
    · exact hv he hf hne
  have he : energy x (S ∪ V) ≤ sSup A := le_csSup hd ⟨_,hs',rfl⟩
  have hdis : Disjoint S V :=
    disjoint_left.mpr fun e he hf => e.same (cross e he e hf)
  have heq : energy x (S ∪ V) = energy x S + energy x V := sum_union hdis
  linarith

lemma Tail.sub (hx : Tail x M u) (hy : Tail y M v) : Tail (x-y) M (2*u + 2*v) := by
  intro S hs hp
  exact (energy_sub x y S).trans (by linarith [hx _ hs hp,hy _ hs hp])

lemma Tail.mono {L : ℕ} (h : Tail x M u) (he : M ≤ L) : Tail x L u := by
  intro S hs hh
  apply h _ hs
  intro e he'
  rcases hh e he' with h|h
  · exact .inl (he.trans_lt h)
  · exact .inr (he.trans h)

lemma head_card {S : Finset Jump} (hs : Good S)
    (h : ∀ e ∈ S, e.p.m ≤ M ∧ e.a < T) :
    S.card ≤ (M+1)*T := by
  have hb : S.card ≤ #((range (M+1)) ×ˢ range T) := by
    apply card_le_card_of_injOn (fun e => (e.p.m,e.a))
    · intro e he
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (h e he).1),mem_range.mpr (h e he).2⟩
    · intro e he f hf heq
      obtain ⟨h1,h2⟩ := Prod.mk.inj heq
      by_contra hn
      rcases hs he hf hn with h|h|h
      · exact h h1
      · exact not_le.mpr e.ab (h.trans_eq h2.symm)
      · exact not_le.mpr f.ab (h.trans_eq h2)
  simpa using hb

def margin (M T : ℕ) : ℝ := ((M:ℝ)+1)*T + 1

lemma margin_pos (M T : ℕ) : 0 < margin M T := by unfold margin; positivity

lemma clipped_end {S : Finset Jump} (hs : Good S)
    (h : ∀ e ∈ S, e.p.m ≤ M ∧ e.a < T)
    (hx : ∀ p : Site, p.2 ≤ T → (x p)^2 ≤ u / margin M T)
    (hu : 0 ≤ u) :
    ∑ e ∈ S, (e.wt * (x (e.p,min e.b T) - x (e.p,e.a)))^2 ≤ 4*u := by
  have hq : (S.card:ℝ) ≤ margin M T := by
    have hl := head_card hs h
    have hh : (S.card:ℝ) ≤ ((M:ℝ)+1)*T := by exact_mod_cast hl
    unfold margin
    linarith
  have hp := margin_pos M T
  have h0 := div_nonneg hu hp.le
  apply (sum_le_card_nsmul S _ (4*(u/margin M T)) ?_).trans
  · rw [nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ 4*(u/margin M T))).trans
    field_simp
    exact le_rfl
  · intro e he
    have ha := hx (e.p,e.a) (h e he).2.le
    have hb := hx (e.p,min e.b T) (min_le_right _ _)
    rw [mul_pow]
    apply (mul_le_of_le_one_left (sq_nonneg _)
      (by nlinarith [e.wt_le,e.wt_pos] : e.wt^2 ≤ 1)).trans
    exact (sqdiff _ _).trans (by linarith)

def late (T : ℕ) (e : Jump) : Jump := ⟨e.p,T,max (T+1) e.b,by omega⟩

lemma late_end {S : Finset Jump} (hs : Good S)
    (h : ∀ e ∈ S, e.p.m ≤ M ∧ e.a < T)
    (hx : Tail x T (u / radius M ^ 2)) :
    ∑ e ∈ S, (e.wt * (x (e.p,e.b) - x (e.p,min e.b T)))^2 ≤ u := by
  let V := S.filter fun e => T < e.b
  have hv : ∀ e ∈ V, ∀ f ∈ V, e ≠ f → (late T e).Apart (late T f) := by
    intro e he f hf hne
    obtain ⟨he,hbe⟩ := mem_filter.mp he
    obtain ⟨hf,hbf⟩ := mem_filter.mp hf
    have hae := (h e he).2
    have haf := (h f hf).2
    rcases hs he hf hne with g|g|g
    · exact .inl g
    · omega
    · omega
  have ht := hx _ (Good.image hv) (by
    intro e he
    obtain ⟨f,_,rfl⟩ := mem_image.mp he
    exact .inr le_rfl)
  rw [energy_image hv] at ht
  have hm := (le_div_iff₀ (pow_pos (radius_pos M) 2)).mp ht
  apply le_trans _ hm
  rw [sum_mul]
  apply le_trans (b := ∑ e ∈ V, (e.wt * (x (e.p,e.b) - x (e.p,min e.b T)))^2)
  · apply le_of_eq
    symm
    apply sum_subset (filter_subset _ _)
    intro e he hn
    have hh : e.b ≤ T := not_lt.mp fun h' => hn (mem_filter.mpr ⟨he,h'⟩)
    simp [min_eq_left hh]
  · apply sum_le_sum
    intro e he
    obtain ⟨he,hb⟩ := mem_filter.mp he
    have hw : e.wt ≤ (late T e).wt * radius M := by
      apply e.wt_le.trans
      simp only [Jump.wt,late]
      split
      · simpa only [one_mul] using one_radius M
      · rw [inv_mul_eq_div]
        exact (one_le_div (radius_pos _)).mpr (radius_mono (h e he).1)
    have hw' := pow_le_pow_left₀ e.wt_pos.le hw 2
    have hu : (late T e).b = e.b := max_eq_right hb
    rw [min_eq_right hb.le,Jump.diff,hu]
    change _ ≤ ((late T e).wt * (x (e.p,e.b) - x (e.p,T)))^2 * _
    rw [mul_pow,mul_pow,mul_right_comm]
    rw [mul_pow] at hw'
    exact mul_le_mul_of_nonneg_right hw' (sq_nonneg _)

lemma finite_control (hx : Tail x M u) (ht : Tail x T (u/radius M ^ 2))
    (hMT : M ≤ T) (hu : 0 ≤ u)
    (hc : ∀ p : Site, p.2 ≤ T → (x p)^2 ≤ u / margin M T) :
    Bound x (11*u) := by
  intro S hs
  let V := S.filter fun e => e.p.m ≤ M ∧ e.a < T
  have hv := hs.mono (show V ⊆ S from filter_subset _ _)
  have he (e) (h : e ∈ V) : e.p.m ≤ M ∧ e.a < T := (mem_filter.mp h).2
  have h1 := clipped_end hv he hc hu
  have h2 := late_end hv he ht
  have h3 : energy x V ≤ 2*(4*u)+2*u := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 2)))
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro e _
    have hr := sqdiff (e.wt * (x (e.p,min e.b T) - x (e.p,e.a)))
      (-(e.wt * (x (e.p,e.b) - x (e.p,min e.b T))))
    unfold Jump.diff
    linarith
  rw [energy_split x S (fun e => e.p.m ≤ M ∧ e.a < T)]
  have h4 := hx _ (hs.mono (filter_subset (fun e => ¬ (e.p.m ≤ M ∧ e.a < T)) S))
    (by intro e h; have hn := (mem_filter.mp h).2; omega)
  change energy x V + _ ≤ _
  linarith

end Bidual

