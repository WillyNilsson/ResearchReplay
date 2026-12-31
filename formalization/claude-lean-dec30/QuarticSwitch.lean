import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# QuarticSwitch

Combinatorial core of the "two independent choices in degree one" indexing
argument (quartic.tex, Section 12). Labels form an abelian group `G` written
multiplicatively. Negation is multiplication by `ε`, where `ε ^ 2 = 1` and
`ε ≠ 1`. The active label `b` satisfies `b ^ 2 = 1` or `b ^ 2 = ε`, and
`b ∉ {1, ε}`.

The two switches are:
* `s`: the sign of `v`, so `v = b` (`s = false`) or `v = ε b` (`s = true`);
* `t`: the relative sign of the second factor, `B_-` (`t = false`) or
  `B_+` (`t = true`). The second-factor label is `sgn t * b * v`.

We show that every label is `1` or `ε`, and we list all four labels. We prove
that the orientation map on `Bool × Bool` is a bijection. Every pair of
orientations is realized by exactly one choice of switches, uniformly
including the case `b ^ 2 = ε`. We also prove the inverse-index check
`γ⁻¹ b = ε` when `γ b = 1` and `b ^ 2 = ε`.
-/

namespace QuarticSwitch

variable {G : Type*} [CommGroup G]

/-- The sign attached to a Boolean: `false ↦ 1`, `true ↦ ε`. -/
def sgn (ε : G) (s : Bool) : G := if s then ε else 1

/-- The label `v` at the first factor. -/
def vlab (ε b : G) (s : Bool) : G := sgn ε s * b

/-- The label used by the second factor (`B_-` if `t = false`, `B_+` if `t = true`). -/
def lab (ε b : G) (s t : Bool) : G := sgn ε t * b * vlab ε b s

/-- Orientation pair produced by the switches `(s, t)`, where `b ^ 2 = sgn ε e`. -/
def orient (e : Bool) (p : Bool × Bool) : Bool × Bool :=
  (p.1, xor (xor p.2 p.1) e)

lemma sgn_mul {ε : G} (hε : ε ^ 2 = 1) (s t : Bool) :
    sgn ε s * sgn ε t = sgn ε (xor s t) := by
  have h : ε * ε = 1 := by rw [← pow_two]; exact hε
  cases s <;> cases t <;> simp [sgn, h]

lemma sgn_injective {ε : G} (hne : ε ≠ 1) : Function.Injective (sgn ε) := by
  intro s t h
  cases s <;> cases t
  · rfl
  · change (1 : G) = ε at h
    exact absurd h.symm hne
  · change ε = (1 : G) at h
    exact absurd h hne
  · rfl

lemma lab_eq {ε b : G} (hε : ε ^ 2 = 1) (s t : Bool) :
    lab ε b s t = sgn ε (xor t s) * b ^ 2 := by
  unfold lab vlab
  rw [mul_mul_mul_comm, sgn_mul hε, pow_two]

lemma exists_e {ε b : G} (hb : b ^ 2 = 1 ∨ b ^ 2 = ε) : ∃ e : Bool, b ^ 2 = sgn ε e := by
  rcases hb with h | h
  · exact ⟨false, by simp [sgn, h]⟩
  · exact ⟨true, by simp [sgn, h]⟩

lemma orient_involutive (e : Bool) : Function.Involutive (orient e) := by
  intro p
  obtain ⟨p1, p2⟩ := p
  cases p1 <;> cases p2 <;> cases e <;> rfl

lemma vlab_sgn (ε b : G) (e s t : Bool) :
    vlab ε b s = sgn ε (orient e (s, t)).1 * b := rfl

lemma lab_sgn {ε b : G} (hε : ε ^ 2 = 1) {e : Bool} (he : b ^ 2 = sgn ε e) (s t : Bool) :
    lab ε b s t = sgn ε (orient e (s, t)).2 := by
  show _ = sgn ε (xor (xor t s) e)
  rw [lab_eq hε, he, sgn_mul hε]

/-- Every second-factor label is `1` or `ε`. -/
theorem lab_one_or_eps {ε b : G} (hε : ε ^ 2 = 1) (hb : b ^ 2 = 1 ∨ b ^ 2 = ε)
    (s t : Bool) : lab ε b s t = 1 ∨ lab ε b s t = ε := by
  obtain ⟨e, he⟩ := exists_e hb
  rw [lab_sgn hε he]
  cases (orient e (s, t)).2
  · left; rfl
  · right; rfl

/-- All four labels explicitly: at `v = b` they are `b²` and `ε b²`. -/
theorem four_labels {ε b : G} (hε : ε ^ 2 = 1) :
    lab ε b false false = b ^ 2 ∧ lab ε b false true = ε * b ^ 2 ∧
    lab ε b true false = ε * b ^ 2 ∧ lab ε b true true = b ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [lab_eq hε] <;> simp [sgn]

/-- The two labels at `v = b` are distinct, the two values of `v` are
distinct, and neither value of `v` lies in `{1, ε}`. -/
theorem labels_distinct {ε b : G} (hε : ε ^ 2 = 1) (hne : ε ≠ 1)
    (hb1 : b ≠ 1) (hbε : b ≠ ε) :
    b ^ 2 ≠ ε * b ^ 2 ∧ vlab ε b false ≠ vlab ε b true ∧
    (∀ s, vlab ε b s ≠ 1 ∧ vlab ε b s ≠ ε) := by
  have hεε : ε * ε = 1 := by rw [← pow_two]; exact hε
  refine ⟨?_, ?_, ?_⟩
  · intro h
    apply hne
    have : 1 * b ^ 2 = ε * b ^ 2 := by rw [one_mul]; exact h
    exact (mul_right_cancel this).symm
  · intro h
    change (1 : G) * b = ε * b at h
    exact hne (mul_right_cancel h).symm
  · intro s
    cases s
    · change (1 : G) * b ≠ 1 ∧ (1 : G) * b ≠ ε
      rw [one_mul]
      exact ⟨hb1, hbε⟩
    · change ε * b ≠ 1 ∧ ε * b ≠ ε
      refine ⟨?_, ?_⟩
      · intro h
        apply hbε
        rw [eq_inv_of_mul_eq_one_right h, inv_eq_of_mul_eq_one_right hεε]
      · intro h
        exact hb1 (mul_left_cancel (h.trans (mul_one ε).symm))

/-- Switching `v` flips both orientations; switching the second factor flips
only the second orientation. -/
theorem switch_effects (e s t : Bool) :
    orient e (!s, t) = (!(orient e (s, t)).1, !(orient e (s, t)).2) ∧
    orient e (s, !t) = ((orient e (s, t)).1, !(orient e (s, t)).2) := by
  cases s <;> cases t <;> cases e <;> exact ⟨rfl, rfl⟩

/-- The orientation map on Bool pairs is a bijection. -/
theorem orient_bijective (e : Bool) : Function.Bijective (orient e) :=
  (orient_involutive e).bijective

/- Principal theorem (scope): for any abelian label group with negation `ε`
(`ε² = 1`, `ε ≠ 1`) and `b² = 1` or `b² = ε`, each pair of orientations
`(o1, o2)` is realized by exactly one pair of switches `(s, t)`. Here
`v = sgn o1 * b` and the second-factor label equals `sgn o2`. This holds
uniformly, including the case `b² = ε`. -/
theorem realize_exactly_once {ε b : G} (hε : ε ^ 2 = 1) (hne : ε ≠ 1)
    (hb : b ^ 2 = 1 ∨ b ^ 2 = ε) (o1 o2 : Bool) :
    ∃! p : Bool × Bool, vlab ε b p.1 = sgn ε o1 * b ∧ lab ε b p.1 p.2 = sgn ε o2 := by
  obtain ⟨e, he⟩ := exists_e hb
  have key : ∀ q : Bool × Bool, orient e q = (o1, o2) ↔
      (vlab ε b q.1 = sgn ε o1 * b ∧ lab ε b q.1 q.2 = sgn ε o2) := by
    intro q
    obtain ⟨q1, q2⟩ := q
    rw [vlab_sgn ε b e q1 q2, lab_sgn hε he q1 q2]
    constructor
    · intro h
      rw [h]
      exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      have a1 := sgn_injective hne (mul_right_cancel h1)
      have a2 := sgn_injective hne h2
      exact Prod.ext a1 a2
  refine ⟨orient e (o1, o2), (key _).1 (orient_involutive e _), ?_⟩
  intro q hq
  have h := (key q).2 hq
  rw [← h, orient_involutive e q]

/-- Inverse-index check: if `γ b = 1` then the original embedding `γ⁻¹ b`
for `v = b` is `b²`, hence equals `ε` when `b² = ε`. -/
theorem inverse_index {ε b γ : G} (hγ : γ * b = 1) (hb : b ^ 2 = ε) :
    γ⁻¹ * b = ε := by
  rw [eq_inv_of_mul_eq_one_left hγ, inv_inv, ← pow_two, hb]

end QuarticSwitch

#print axioms QuarticSwitch.realize_exactly_once
#print axioms QuarticSwitch.orient_bijective
#print axioms QuarticSwitch.lab_one_or_eps
#print axioms QuarticSwitch.four_labels
#print axioms QuarticSwitch.labels_distinct
#print axioms QuarticSwitch.switch_effects
#print axioms QuarticSwitch.inverse_index
