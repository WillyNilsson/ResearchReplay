import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# OddDifferential: the linear-algebra steps of Section 8 ("The forced derivation")

We model the grading of the cohomology `U` by `E : ℤ → Submodule K U`.

* `Disjointness E` says each degree is disjoint from the span of all other degrees.
  This is the usual independence of the family, stated explicitly.
* `(⨆ i, E i) = ⊤` says the degrees span `U`.
* An endomorphism `f` is homogeneous of degree `d` (`IsHom E d f`) if it maps
  `E i` into `E (i + d)`.

Scope. We prove only the linear and spanning steps of Section 8. The inputs coming
from geometry are isolated as explicit hypotheses. These are the Lefschetz operator
`L`, the primitive subspaces `Prim i`, the vanishing `L^(n-i+1) = 0` on `Prim i`,
the injectivity of `L^k` on `E j` for `k ≤ n - j`, and the spanning of `U` by the
`L^u (Prim i)`. Hard Lefschetz itself is not proved here.
-/

namespace OddDifferential

variable {K U : Type*} [Field K] [AddCommGroup U] [Module K U]

/-- Disjoint degrees: each `E i` is disjoint from the span of the other degrees. -/
def Disjointness (E : ℤ → Submodule K U) : Prop :=
  ∀ i, Disjoint (E i) (⨆ j, ⨆ (_ : j ≠ i), E j)

/-- `f` is homogeneous of degree `d`. -/
def IsHom (E : ℤ → Submodule K U) (d : ℤ) (f : Module.End K U) : Prop :=
  ∀ i, ∀ v ∈ E i, f v ∈ E (i + d)

/-- Composition in `Module.End` evaluated at a vector. -/
theorem mul_app (f g : Module.End K U) (v : U) : (f * g) v = f (g v) := rfl

theorem zero_of_disj {p q : Submodule K U} (h : Disjoint p q) {x : U}
    (hp : x ∈ p) (hq : x ∈ q) : x = 0 :=
  (Submodule.mem_bot K).mp (h.le_bot (Submodule.mem_inf.mpr ⟨hp, hq⟩))

theorem mem_sup_ne {E : ℤ → Submodule K U} {i j : ℤ} (hj : j ≠ i) {x : U}
    (hx : x ∈ E j) : x ∈ ⨆ k, ⨆ (_ : k ≠ i), E k :=
  (le_iSup₂ (f := fun (k : ℤ) (_ : k ≠ i) => E k) j hj) hx

/-- An endomorphism vanishing on every degree vanishes, since the degrees span. -/
theorem eq_zero_of_spanning {E : ℤ → Submodule K U} (hspan : (⨆ i, E i) = ⊤)
    (f : Module.End K U) (h : ∀ i, ∀ v ∈ E i, f v = 0) : f = 0 := by
  have hle : (⨆ i, E i) ≤ LinearMap.ker f :=
    iSup_le fun i v hv => LinearMap.mem_ker.mpr (h i v hv)
  refine LinearMap.ext fun v => ?_
  have hv : v ∈ LinearMap.ker f := hle (by rw [hspan]; exact Submodule.mem_top)
  rw [LinearMap.mem_ker] at hv
  rw [hv, LinearMap.zero_apply]

/-- Commuting with grading projections implies preserving each degree. -/
theorem preserves_of_commute_proj {E : ℤ → Submodule K U} (hspan : (⨆ i, E i) = ⊤)
    (P : ℤ → Module.End K U)
    (hP : ∀ i j, ∀ v ∈ E j, P i v = if j = i then v else 0)
    (S : Module.End K U) (hc : ∀ i, S * P i = P i * S) :
    ∀ i, ∀ v ∈ E i, S v ∈ E i := by
  intro i v hv
  have hrange : ∀ w, P i w ∈ E i := by
    have hle : (⨆ j, E j) ≤ (E i).comap (P i) := iSup_le fun j w hw => by
      rw [Submodule.mem_comap, hP i j w hw]
      split_ifs with h
      · subst h; exact hw
      · exact Submodule.zero_mem _
    intro w
    exact hle (by rw [hspan]; exact Submodule.mem_top)
  have hPv : P i v = v := by rw [hP i i v hv]; simp
  have hS : S v = P i (S v) := by
    have := DFunLike.congr_fun (hc i) v
    simp only [mul_app, hPv] at this
    exact this
  rw [hS]
  exact hrange _

/-- Scope: `A ∘ B + C ∘ D` with `A, B, C, D` homogeneous of strictly positive degrees
vanishes if it preserves every degree `E i`. The degrees of the two compositions may
differ. -/
theorem sum_comp_eq_zero {E : ℤ → Submodule K U} (hd : Disjointness E)
    (hspan : (⨆ i, E i) = ⊤)
    (A B C D : Module.End K U) (p q r s : ℤ)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hA : IsHom E p A) (hB : IsHom E q B) (hC : IsHom E r C) (hD : IsHom E s D)
    (hpres : ∀ i, ∀ v ∈ E i, (A * B + C * D) v ∈ E i) :
    A * B + C * D = 0 := by
  apply eq_zero_of_spanning hspan
  intro i v hv
  have hx : A (B v) ∈ E (i + q + p) := hA (i + q) (B v) (hB i v hv)
  have hy : C (D v) ∈ E (i + s + r) := hC (i + s) (D v) (hD i v hv)
  have hS : A (B v) + C (D v) ∈ E i := by
    have := hpres i v hv
    simpa only [LinearMap.add_apply, mul_app] using this
  simp only [LinearMap.add_apply, mul_app]
  by_cases h : i + q + p = i + s + r
  · have hy' : C (D v) ∈ E (i + q + p) := by rw [h]; exact hy
    have hsum : A (B v) + C (D v) ∈ E (i + q + p) := Submodule.add_mem _ hx hy'
    exact zero_of_disj (hd i) hS (mem_sup_ne (by omega) hsum)
  · have hx0 : A (B v) = 0 := by
      have hmem : A (B v) ∈ ⨆ j, ⨆ (_ : j ≠ i + q + p), E j := by
        have e : A (B v) = (A (B v) + C (D v)) - C (D v) := eq_sub_of_add_eq rfl
        rw [e]
        exact Submodule.sub_mem _ (mem_sup_ne (by omega) hS) (mem_sup_ne (by omega) hy)
      exact zero_of_disj (hd _) hx hmem
    have hy0 : C (D v) = 0 := by
      have hmem : C (D v) ∈ ⨆ j, ⨆ (_ : j ≠ i + s + r), E j := by
        have e : C (D v) = (A (B v) + C (D v)) - A (B v) :=
          eq_sub_of_add_eq (add_comm _ _)
        rw [e]
        exact Submodule.sub_mem _ (mem_sup_ne (by omega) hS) (mem_sup_ne (by omega) hx)
      exact zero_of_disj (hd _) hy hmem
    rw [hx0, hy0, add_zero]

/-- Scope: the same statement, assuming commutation with the grading projections
`P i`. Here `P i` is the identity on `E i` and zero on `E j` for `j ≠ i`. -/
theorem sum_comp_eq_zero_of_proj {E : ℤ → Submodule K U} (hd : Disjointness E)
    (hspan : (⨆ i, E i) = ⊤) (P : ℤ → Module.End K U)
    (hP : ∀ i j, ∀ v ∈ E j, P i v = if j = i then v else 0)
    (A B C D : Module.End K U) (p q r s : ℤ)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hA : IsHom E p A) (hB : IsHom E q B) (hC : IsHom E r C) (hD : IsHom E s D)
    (hc : ∀ i, (A * B + C * D) * P i = P i * (A * B + C * D)) :
    A * B + C * D = 0 :=
  sum_comp_eq_zero hd hspan A B C D p q r s hp hq hr hs hA hB hC hD
    (preserves_of_commute_proj hspan P hP _ hc)

/-- Scope: square zero in characteristic zero. If `D` is homogeneous of degree `a > 0`
and the anticommutator `D D + D D` preserves every degree, then `D ∘ D = 0`. -/
theorem sq_eq_zero [CharZero K] {E : ℤ → Submodule K U} (hd : Disjointness E)
    (hspan : (⨆ i, E i) = ⊤) (D : Module.End K U) (a : ℤ) (ha : 0 < a)
    (hD : IsHom E a D) (hpres : ∀ i, ∀ v ∈ E i, (D * D + D * D) v ∈ E i) :
    D * D = 0 := by
  have h := sum_comp_eq_zero hd hspan D D D D a a a a ha ha ha ha hD hD hD hD hpres
  refine LinearMap.ext fun v => ?_
  have hv := DFunLike.congr_fun h v
  simp only [LinearMap.add_apply, mul_app, LinearMap.zero_apply] at hv
  have h2 : (2 : K) • D (D v) = 0 := by rw [two_smul]; exact hv
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 two_ne_zero
  · rw [mul_app, h3, LinearMap.zero_apply]

/-- Scope: square zero in characteristic zero, assuming that `D D + D D` commutes with
the grading projections. -/
theorem sq_eq_zero_of_proj [CharZero K] {E : ℤ → Submodule K U} (hd : Disjointness E)
    (hspan : (⨆ i, E i) = ⊤) (P : ℤ → Module.End K U)
    (hP : ∀ i j, ∀ v ∈ E j, P i v = if j = i then v else 0)
    (D : Module.End K U) (a : ℤ) (ha : 0 < a) (hD : IsHom E a D)
    (hc : ∀ i, (D * D + D * D) * P i = P i * (D * D + D * D)) :
    D * D = 0 :=
  sq_eq_zero hd hspan D a ha hD (preserves_of_commute_proj hspan P hP _ hc)

/-- Scope: the "strictly positive degree" step. Let `D` be homogeneous of degree
`a < 0` and commute with `L`. Assume the following, which are the Lefschetz inputs.
Each primitive subspace `Prim i ⊆ E i` (`i ≤ n`) is killed by `L^(n-i+1)`. Each
`L^k` is injective on `E j` when `k ≤ n - j`. The spaces `L^u (Prim i)` span `U`.
Then `D = 0`. -/
theorem neg_degree_eq_zero (E : ℤ → Submodule K U) (n a : ℤ) (ha : a < 0)
    (L D : Module.End K U) (hc : D * L = L * D)
    (Prim : ℤ → Submodule K U) (hPrimE : ∀ i, Prim i ≤ E i)
    (hD : IsHom E a D)
    (hkill : ∀ i ≤ n, ∀ v ∈ Prim i, (L ^ (n - i + 1).toNat) v = 0)
    (hinj : ∀ j : ℤ, ∀ k : ℕ, (k : ℤ) ≤ n - j → ∀ w ∈ E j, (L ^ k) w = 0 → w = 0)
    (hspan : (⨆ i, ⨆ (_ : i ≤ n), ⨆ u : ℕ, (Prim i).map (L ^ u)) = ⊤) :
    D = 0 := by
  have hcomm : ∀ k : ℕ, ∀ w, D ((L ^ k) w) = (L ^ k) (D w) := by
    intro k w
    have := DFunLike.congr_fun ((Commute.pow_right (show Commute D L from hc) k).eq) w
    simpa only [mul_app] using this
  have hprim : ∀ i ≤ n, ∀ v ∈ Prim i, D v = 0 := by
    intro i hi v hv
    have hDv : D v ∈ E (i + a) := hD i v (hPrimE i hv)
    have hk : (((n - i + 1).toNat : ℕ) : ℤ) = n - i + 1 := Int.toNat_of_nonneg (by linarith)
    apply hinj (i + a) (n - i + 1).toNat (by rw [hk]; linarith) (D v) hDv
    rw [← hcomm, hkill i hi v hv, map_zero]
  have hle : (⨆ i, ⨆ (_ : i ≤ n), ⨆ u : ℕ, (Prim i).map (L ^ u)) ≤ LinearMap.ker D := by
    refine iSup_le fun i => iSup_le fun hi => iSup_le fun u => ?_
    intro w hw
    rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩
    rw [LinearMap.mem_ker, hcomm, hprim i hi v hv, map_zero]
  refine LinearMap.ext fun w => ?_
  have hw : w ∈ LinearMap.ker D := hle (by rw [hspan]; exact Submodule.mem_top)
  rw [LinearMap.mem_ker] at hw
  rw [hw, LinearMap.zero_apply]

end OddDifferential

#print axioms OddDifferential.sum_comp_eq_zero
#print axioms OddDifferential.sum_comp_eq_zero_of_proj
#print axioms OddDifferential.sq_eq_zero
#print axioms OddDifferential.sq_eq_zero_of_proj
#print axioms OddDifferential.neg_degree_eq_zero
