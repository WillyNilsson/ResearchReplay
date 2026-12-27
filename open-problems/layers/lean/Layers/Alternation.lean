import Layers.Fusion

/-!
# Alternating products and the finite propagation argument

Revealing a variable of one word leaves the other word's marginal
unchanged. This allows a family of pointwise bounds to become a single
simultaneous bound at a leaf. The indexing set for the bounds can be
arbitrary, even uncountable.
-/
noncomputable section
open Set Filter
namespace Layers

abbrev Pair := Word × Word

/-- Left and right choices strictly alternate. -/
def alt : ℕ → Ultrafilter Pair
| 0 => pure ([],[])
| n+1 => U >>= fun a ↦ alt n >>= fun p ↦ pure (a::p.2, p.1)

theorem alt_step {n : ℕ} {P : Pair → Prop} :
    (∀ᶠ p : Pair in alt (n+1), P p) ↔ ∀ᶠ a in U, ∀ᶠ q : Pair in alt n, P (a::q.2,q.1) := Iff.rfl

theorem alt_second {n : ℕ} {P : Word → Prop} :
    (∀ᶠ p : Pair in alt (n+1), P p.2) ↔ ∀ᶠ q : Pair in alt n, P q.1 := by
  rw [alt_step]
  exact ⟨fun h ↦ h.exists.choose_spec, fun h ↦ Eventually.of_forall (fun _ ↦ h)⟩

theorem alt_left {d : ℕ} {P : Word → Prop} :
    (∀ᶠ p : Pair in alt (2*d), P p.1) ↔ ∀ᶠ w in tuples d, P w := by
  induction d generalizing P with
  | zero => exact Iff.rfl
  | succ d ih =>
    rw [Nat.mul_succ, alt_step, at_succ]
    exact eventually_congr (Eventually.of_forall fun i ↦
      (alt_second (P := fun w ↦ P (i::w))).trans (ih (P := fun w ↦ P (i::w))))

theorem alt_right {d : ℕ} {P : Word → Prop} :
    (∀ᶠ p : Pair in alt (2*d), P p.2) ↔ ∀ᶠ w in tuples d, P w := by
  induction d generalizing P with
  | zero => exact Iff.rfl
  | succ d ih =>
    rw [Nat.mul_succ, alt_second, alt_step, at_succ]
    exact eventually_congr (Eventually.of_forall fun i ↦ ih (P := fun w ↦ P (i::w)))

/-- Alternation with weak or strict inequalities. -/
inductive Inter (R : ℕ → ℕ → Prop) : Word → Word → Prop
| nil : Inter R [] []
| cons {a : ℕ} {x y : Word} : (∀ b ∈ x, R a b) → (∀ b ∈ y, R a b) →
    Inter R y x → Inter R (a::x) y

def Edge (d : ℕ) (x y : Word) : Prop :=
  x.length = d ∧ y.length = d ∧ Increasing x ∧ Increasing y ∧ Inter (· ≤ ·) x y

theorem alt_sorted (n c : ℕ) :
    ∀ᶠ p : Pair in alt n, Increasing p.1 ∧ Increasing p.2 ∧ Inter (· ≤ ·) p.1 p.2 ∧
      (∀ a ∈ p.1, c < a) ∧ (∀ b ∈ p.2, c < b) := by
  induction n generalizing c with
  | zero =>
    change Increasing [] ∧ Increasing [] ∧ Inter (· ≤ ·) [] [] ∧
      (∀ a ∈ ([] : Word), c < a) ∧ (∀ b ∈ ([] : Word), c < b)
    exact ⟨.nil, .nil, .nil, by simp, by simp⟩
  | succ n ih =>
    rw [alt_step]
    filter_upwards [tailU c] with a ha
    filter_upwards [ih a] with q hq
    obtain ⟨hx, hy, hi, h1, h2⟩ := hq
    refine ⟨List.pairwise_cons.mpr ⟨h2, hy⟩, hx,
      .cons (fun b hb ↦ (h2 b hb).le) (fun b hb ↦ (h1 b hb).le) hi, ?_,
      fun b hb ↦ ha.trans (h1 b hb)⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | h
    · exact ha
    · exact ha.trans (h2 b h)

theorem power_length {α : Type} (F : Ultrafilter α) (d : ℕ) :
    ∀ᶠ x : List α in power F d, x.length = d := by
  induction d with
  | zero => exact at_zero.mpr rfl
  | succ n ih =>
    apply at_succ.mpr
    exact Eventually.of_forall fun _ ↦ ih.mono fun _ h ↦ congrArg Nat.succ h

theorem alt_edge (d : ℕ) : ∀ᶠ p : Pair in alt (2*d), Edge d p.1 p.2 := by
  have h := power_length U d
  filter_upwards [alt_left.mpr h, alt_right.mpr h, alt_sorted (2*d) 0] with p hx hy he
  exact ⟨hx, hy, he.1, he.2.1, he.2.2.1⟩

/-- The pointwise estimate costs at most L at each revelation. -/
theorem propagate {I : Type} {L b n : ℕ} {F G : Word → I → ℕ}
    (hpt : ∀ s, ∀ᶠ p : Pair in alt n, G p.2 s ≤ b)
    (h : ∀ᶠ p : Pair in alt n,
      (∀ s, F p.1 s ≤ G p.2 s + L ∧ G p.2 s ≤ F p.1 s + L) ∧
        (∃ s, b + n * L < F p.1 s) ∧ ∃ s, b + n * L < G p.2 s) :
    False := by
  induction n generalizing b F G with
  | zero =>
    change (∀ s, F [] s ≤ G [] s + L ∧ G [] s ≤ F [] s + L) ∧
      (∃ s, b + 0 * L < F [] s) ∧ ∃ s, b + 0 * L < G [] s at h
    obtain ⟨s, hs⟩ := h.2.2
    have hh : G [] s ≤ b := hpt s
    omega
  | succ n ih =>
    obtain ⟨a, ha⟩ := (alt_step.mp h).exists
    let H : Word → I → ℕ := fun w ↦ F (a::w)
    apply ih (F := G) (G := H) (b := b+L)
    · intro s
      filter_upwards [ha, (alt_second (P := fun w ↦ G w s ≤ b)).mp (hpt s)] with q hh hq
      exact (hh.1 s).1.trans (Nat.add_le_add_right hq L)
    · rw [show b + L + n * L = b + (n+1)*L by rw [Nat.succ_mul]; omega]
      exact ha.mono fun q hq ↦ ⟨fun s ↦ (hq.1 s).symm, hq.2.2, hq.2.1⟩

theorem uniform_bound {I : Type} {L b d : ℕ} (F : Word → I → ℕ)
    (hpt : ∀ s, ∀ᶠ w in tuples d, F w s ≤ b)
    (he : ∀ᶠ p : Pair in alt (2*d), ∀ s,
       F p.1 s ≤ F p.2 s + L ∧ F p.2 s ≤ F p.1 s + L) :
    ∀ᶠ w in tuples d, ∀ s, F w s ≤ b + (2*d)*L := by
  by_contra hn
  have hh : ∀ᶠ w in tuples d, ∃ s, b + (2*d)*L < F w s :=
    (Ultrafilter.eventually_not.mpr hn).mono fun w hw ↦ by
      obtain ⟨s, hs⟩ := not_forall.mp hw
      exact ⟨s, lt_of_not_ge hs⟩
  exact propagate (F := F) (G := F) (b := b) (L := L) (n := 2*d)
    (fun s ↦ alt_right.mpr (hpt s))
    (he.and ((alt_left.mpr hh).and (alt_right.mpr hh)))

theorem fixed_of_equal {α : Type} {d : ℕ} (f : Word → α)
    (h : ∀ᶠ p : Pair in alt (2*d), f p.1 = f p.2) : ∃ a, ∀ᶠ w in tuples d, f w = a := by
  classical
  by_contra hn
  let F : Word → α → ℕ := fun w a ↦ if f w = a then 1 else 0
  have hp (a : α) : ∀ᶠ w in tuples d, F w a ≤ 0 := by
    have hh : ¬∀ᶠ w in tuples d, f w = a := fun e ↦ hn ⟨a,e⟩
    filter_upwards [Ultrafilter.eventually_not.mpr hh] with w hw
    simp [F,hw]
  have hb := uniform_bound (L := 0) F hp (h.mono fun p he s ↦ by simp [F,he])
  obtain ⟨w, hw⟩ := hb.exists
  simpa [F] using hw (f w)

end Layers
