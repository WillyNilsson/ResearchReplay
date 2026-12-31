import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# PunctureFlat: the flat interval kernel identity, purely algebraically

Dictionary with the draft (§5), with `n = a + b - 1`:

* `M  = A_n`      (the long module),
* `B  = A_b`      (the intermediate module, with its `t`-action `t`),
* `B' = A_{b-1}`, with `q : A_b → A_{b-1}` the restriction and
  `τ : A_{b-1} → A_b` the injective multiplication-by-`t` inclusion,
  so that `t = τ ∘ q` on `A_b`,
* `E  = A_1`      (the reduction), `A = A_a`,
* `p  : A_n → A_b`  the restriction, `G = im p`,
* `i  : A_a → A_n`  the inclusion "multiplication by `t^(b-1)`",
* `u  : A_1 → A_b`  the inclusion "multiplication by `t^(b-1)`" (injective),
* `σA : A_a → A_1`, `σM : A_n → A_1`, `r : A_b → A_1` the reductions,
  so `L_a = im σA`, `L_n = im σM`.

Hypotheses are the exactness / compatibility statements of the tower:
`ker (A_n → A_{b-1}) ⊆ im (t^(b-1) : A_a → A_n)`, injectivity of the
inclusions, commutation of restriction with inclusion and reduction,
`t^(b-1) = u ∘ r` on `A_b`, `t^b = 0` on `A_b`, and the interval
equality `L_a = L_{a+b-1}`.  The kernel identity on `G` is *derived*.
-/

namespace PunctureFlat

theorem pow_apply_pow {k B : Type*} [Field k] [AddCommGroup B] [Module k B]
    (t : Module.End k B) (m n : ℕ) (x : B) :
    (t ^ m) ((t ^ n) x) = (t ^ (m + n)) x :=
  (congrArg (fun f : Module.End k B => f x) (pow_add t m n)).symm

theorem pow_succ_apply {k B : Type*} [Field k] [AddCommGroup B] [Module k B]
    (t : Module.End k B) (n : ℕ) (x : B) :
    (t ^ (n + 1)) x = t ((t ^ n) x) :=
  congrArg (fun f : Module.End k B => f x) (pow_succ' t n)

theorem pow_zero_apply {k B : Type*} [Field k] [AddCommGroup B] [Module k B]
    (t : Module.End k B) (x : B) : (t ^ 0) x = x :=
  congrArg (fun f : Module.End k B => f x) (pow_zero t)

theorem pow_one_apply {k B : Type*} [Field k] [AddCommGroup B] [Module k B]
    (t : Module.End k B) (x : B) : (t ^ 1) x = t x := by
  rw [pow_one]

-- Scope: nilpotent induction. On a `t`-stable subspace `G` with `t^b = 0`
-- and `ker t = t^(b-1) G`, one has `ker t^j = t^(b-j) G` for all `j ≤ b`;
-- in particular `ker t^(b-1) = t G`.
theorem nilpotent_kernel {k B : Type*} [Field k] [AddCommGroup B] [Module k B]
    (t : Module.End k B) (G : Submodule k B) (b : ℕ)
    (hG : ∀ x ∈ G, t x ∈ G)
    (hnil : ∀ x ∈ G, (t ^ b) x = 0)
    (hker : ∀ x ∈ G, t x = 0 → ∃ y ∈ G, x = (t ^ (b - 1)) y) :
    ∀ j, j ≤ b → ∀ x ∈ G, ((t ^ j) x = 0 ↔ ∃ y ∈ G, x = (t ^ (b - j)) y) := by
  have hpowG : ∀ n, ∀ x ∈ G, (t ^ n) x ∈ G := by
    intro n
    induction n with
    | zero => intro x hx; rw [pow_zero_apply]; exact hx
    | succ n ih => intro x hx; rw [pow_succ_apply]; exact hG _ (ih x hx)
  intro j
  induction j with
  | zero =>
    intro _ x hx
    rw [pow_zero_apply, Nat.sub_zero]
    constructor
    · intro h0
      exact ⟨0, G.zero_mem, by rw [h0, map_zero]⟩
    · rintro ⟨y, hy, rfl⟩
      exact hnil y hy
  | succ j ih =>
    intro hj x hx
    constructor
    · intro h
      have h1 : (t ^ j) (t x) = 0 := by
        rw [← pow_one_apply t x, pow_apply_pow]; exact h
      obtain ⟨y, hy, hxy⟩ := (ih (by omega) (t x) (hG x hx)).mp h1
      have hbj : b - j = (b - (j + 1)) + 1 := by omega
      have h2 : t (x - (t ^ (b - (j + 1))) y) = 0 := by
        rw [map_sub, hxy, hbj, pow_succ_apply, sub_self]
      obtain ⟨z, hz, hxz⟩ := hker _ (G.sub_mem hx (hpowG _ y hy)) h2
      refine ⟨y + (t ^ j) z, G.add_mem hy (hpowG j z hz), ?_⟩
      rw [map_add, pow_apply_pow, show b - (j + 1) + j = b - 1 by omega, ← hxz]
      abel
    · rintro ⟨y, hy, rfl⟩
      rw [pow_apply_pow, show j + 1 + (b - (j + 1)) = b by omega]
      exact hnil y hy

-- Scope: the flat interval kernel identity. From the exactness/compatibility
-- hypotheses of the tower and `L_a = L_{a+b-1}`, for `G = im(A_{a+b-1} → A_b)`:
-- (1) ker(t|G) = t^(b-1) G, (2) ker(t^(b-1)|G) = t G, and (3)-(5) reduction
-- `r : G → A_1` lands in `L`, is onto `L`, and has kernel exactly `t G`,
-- i.e. `G / t G ≅ L` (first isomorphism theorem).
theorem flat_interval_kernel
    {k M B B' E A : Type*} [Field k]
    [AddCommGroup M] [Module k M] [AddCommGroup B] [Module k B]
    [AddCommGroup B'] [Module k B'] [AddCommGroup E] [Module k E]
    [AddCommGroup A] [Module k A]
    (b : ℕ) (hb : 1 ≤ b)
    (tM : Module.End k M) (t : Module.End k B)
    (p : M →ₗ[k] B) (q : B →ₗ[k] B') (τ : B' →ₗ[k] B)
    (i : A →ₗ[k] M) (u : E →ₗ[k] B) (σA : A →ₗ[k] E) (σM : M →ₗ[k] E)
    (r : B →ₗ[k] E)
    (ht : ∀ x, t x = τ (q x)) (hτ : Function.Injective τ)
    (hexact : ∀ x, q (p x) = 0 → ∃ y, i y = x)
    (hpt : ∀ x, p (tM x) = t (p x))
    (hpi : ∀ y, p (i y) = u (σA y))
    (hur : ∀ x, u (r x) = (t ^ (b - 1)) x)
    (hrp : ∀ x, r (p x) = σM x)
    (hnil : ∀ x, (t ^ b) x = 0)
    (hu : Function.Injective u)
    (hL : LinearMap.range σA = LinearMap.range σM) :
    (∀ g ∈ LinearMap.range p,
      (t g = 0 ↔ ∃ h ∈ LinearMap.range p, g = (t ^ (b - 1)) h)) ∧
    (∀ g ∈ LinearMap.range p,
      ((t ^ (b - 1)) g = 0 ↔ ∃ h ∈ LinearMap.range p, g = t h)) ∧
    (∀ g ∈ LinearMap.range p, r g ∈ LinearMap.range σM) ∧
    (∀ e ∈ LinearMap.range σM, ∃ g ∈ LinearMap.range p, r g = e) ∧
    (∀ g ∈ LinearMap.range p, (r g = 0 ↔ ∃ h ∈ LinearMap.range p, g = t h)) := by
  have part1 : ∀ g ∈ LinearMap.range p,
      (t g = 0 ↔ ∃ h ∈ LinearMap.range p, g = (t ^ (b - 1)) h) := by
    intro g hg
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hg
    constructor
    · intro h0
      have hq : q (p x) = 0 := by
        apply hτ
        rw [← ht, h0, map_zero]
      obtain ⟨y, rfl⟩ := hexact x hq
      have hmem : σA y ∈ LinearMap.range σM := by
        rw [← hL]; exact LinearMap.mem_range_self σA y
      obtain ⟨z, hz⟩ := LinearMap.mem_range.mp hmem
      refine ⟨p z, LinearMap.mem_range_self p z, ?_⟩
      rw [hpi, ← hz, ← hrp, hur]
    · rintro ⟨h, _, he⟩
      rw [he, ← pow_one_apply t, pow_apply_pow, show 1 + (b - 1) = b by omega]
      exact hnil h
  have hGt : ∀ g ∈ LinearMap.range p, t g ∈ LinearMap.range p := by
    intro g hg
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hg
    rw [← hpt]
    exact LinearMap.mem_range_self p (tM x)
  have part2 : ∀ g ∈ LinearMap.range p,
      ((t ^ (b - 1)) g = 0 ↔ ∃ h ∈ LinearMap.range p, g = t h) := by
    intro g hg
    have key := nilpotent_kernel t (LinearMap.range p) b hGt (fun x _ => hnil x)
      (fun x hx h0 => (part1 x hx).mp h0) (b - 1) (by omega) g hg
    rw [show b - (b - 1) = 1 by omega] at key
    simpa only [pow_one] using key
  have part3 : ∀ g ∈ LinearMap.range p, r g ∈ LinearMap.range σM := by
    intro g hg
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hg
    rw [hrp]
    exact LinearMap.mem_range_self σM x
  have part4 : ∀ e ∈ LinearMap.range σM, ∃ g ∈ LinearMap.range p, r g = e := by
    intro e he
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp he
    exact ⟨p x, LinearMap.mem_range_self p x, hrp x⟩
  have part5 : ∀ g ∈ LinearMap.range p,
      (r g = 0 ↔ ∃ h ∈ LinearMap.range p, g = t h) := by
    intro g hg
    constructor
    · intro h0
      apply (part2 g hg).mp
      rw [← hur, h0, map_zero]
    · rintro ⟨h, _, he⟩
      apply hu
      rw [map_zero, hur, he, ← pow_one_apply t h, pow_apply_pow,
        show b - 1 + 1 = b by omega]
      exact hnil h
  exact ⟨part1, part2, part3, part4, part5⟩

end PunctureFlat

#print axioms PunctureFlat.nilpotent_kernel
#print axioms PunctureFlat.flat_interval_kernel
