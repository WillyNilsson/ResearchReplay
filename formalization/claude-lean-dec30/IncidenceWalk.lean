import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# IncidenceWalk

General orbit part of the formula: for a permutation `σ` of a finite type `I`
and integer weights `ε` with `ε (σ^[n] j) = 1 - ε j`, the sums
`r j = ∑_{u<n} (1 - ε (σ^[u] j))` satisfy the walk identity and the complement
identity. On every `σ`-orbit (indeed on every nonempty `σ`-stable finset),
the minimum `a` and the maximum `c` of `r` satisfy `a + c = n` and `c - a ≥ 1`.

Remarks: the hypotheses `n ≥ 1` and `ε j ∈ {0,1}` are not needed for these
identities. Only integrality of `ε` and the complement rule are used, so they
are omitted. The finite extrema are realised as `Finset.min'` and
`Finset.max'` of the image of `r`, and they are attained.
-/

namespace IncidenceWalk

variable {I : Type*} (σ : I ≃ I) (n : ℕ) (ε : I → ℤ)

/-- `r j = ∑_{u=0}^{n-1} (1 - ε (σ^[u] j))`. -/
def r (j : I) : ℤ := ∑ u ∈ Finset.range n, (1 - ε ((⇑σ)^[u] j))

/-- Walk identity: `r (σ j) - r j = 2 ε j - 1`. -/
theorem walk (hcomp : ∀ j, ε ((⇑σ)^[n] j) = 1 - ε j) (j : I) :
    r σ n ε (σ j) - r σ n ε j = 2 * ε j - 1 := by
  have h : ∀ u : ℕ, (⇑σ)^[u] (σ j) = (⇑σ)^[u+1] j :=
    fun u => (Function.iterate_succ_apply _ _ _).symm
  have h1 : r σ n ε (σ j) = ∑ u ∈ Finset.range n, (1 - ε ((⇑σ)^[u+1] j)) := by
    unfold r
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [h u]
  have h0 : r σ n ε j = ∑ u ∈ Finset.range n, (1 - ε ((⇑σ)^[u] j)) := rfl
  have key : ∑ u ∈ Finset.range n, (1 - ε ((⇑σ)^[u+1] j)) + (1 - ε ((⇑σ)^[0] j))
      = ∑ u ∈ Finset.range n, (1 - ε ((⇑σ)^[u] j)) + (1 - ε ((⇑σ)^[n] j)) :=
    (Finset.sum_range_succ' (fun u => 1 - ε ((⇑σ)^[u] j)) n).symm.trans
      (Finset.sum_range_succ (fun u => 1 - ε ((⇑σ)^[u] j)) n)
  have h00 : ε ((⇑σ)^[0] j) = ε j := rfl
  rw [hcomp] at key
  rw [h1, h0]
  linarith [key, h00]

/-- Complement identity: `r (σ^[n] j) = n - r j`. -/
theorem complement (hcomp : ∀ j, ε ((⇑σ)^[n] j) = 1 - ε j) (j : I) :
    r σ n ε ((⇑σ)^[n] j) = n - r σ n ε j := by
  unfold r
  have this : ∀ u ∈ Finset.range n,
      (1 - ε ((⇑σ)^[u] ((⇑σ)^[n] j))) = ε ((⇑σ)^[u] j) := by
    intro u _
    rw [← Function.iterate_add_apply, Nat.add_comm u n, Function.iterate_add_apply, hcomp]
    ring
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one]
  ring

variable [DecidableEq I]

theorem image_ne (O : Finset I) (h : O.Nonempty) : (O.image (r σ n ε)).Nonempty := by
  obtain ⟨x, hx⟩ := h
  exact ⟨_, Finset.mem_image_of_mem _ hx⟩

/-- Minimum of `r` over a nonempty finset. -/
def rmin (O : Finset I) (h : O.Nonempty) : ℤ := (O.image (r σ n ε)).min' (image_ne σ n ε O h)

/-- Maximum of `r` over a nonempty finset. -/
def rmax (O : Finset I) (h : O.Nonempty) : ℤ := (O.image (r σ n ε)).max' (image_ne σ n ε O h)

/-- Extrema on any nonempty `σ`-stable finset: `min + max = n`, `max - min ≥ 1`. -/
theorem extrema_closed (hcomp : ∀ j, ε ((⇑σ)^[n] j) = 1 - ε j)
    (O : Finset I) (hne : O.Nonempty) (hcl : ∀ x ∈ O, σ x ∈ O) :
    rmin σ n ε O hne + rmax σ n ε O hne = n ∧
      1 ≤ rmax σ n ε O hne - rmin σ n ε O hne := by
  have hiter : ∀ k : ℕ, ∀ x ∈ O, (⇑σ)^[k] x ∈ O := by
    intro k
    induction k with
    | zero => intro x hx; exact hx
    | succ k ih => intro x hx; exact ih (σ x) (hcl x hx)
  have hlo : ∀ z ∈ O, rmin σ n ε O hne ≤ r σ n ε z := by
    intro z hz
    unfold rmin
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hz)
  have hhi : ∀ z ∈ O, r σ n ε z ≤ rmax σ n ε O hne := by
    intro z hz
    unfold rmax
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hz)
  obtain ⟨y, hy, hya⟩ : ∃ y ∈ O, r σ n ε y = rmin σ n ε O hne := by
    have := Finset.min'_mem (O.image (r σ n ε)) (image_ne σ n ε O hne)
    rw [Finset.mem_image] at this
    unfold rmin
    exact this
  obtain ⟨x, hx, hxc⟩ : ∃ x ∈ O, r σ n ε x = rmax σ n ε O hne := by
    have := Finset.max'_mem (O.image (r σ n ε)) (image_ne σ n ε O hne)
    rw [Finset.mem_image] at this
    unfold rmax
    exact this
  have h1 := hlo _ (hiter n x hx)
  have h2 := hhi _ (hiter n y hy)
  rw [complement σ n ε hcomp] at h1 h2
  refine ⟨by linarith, ?_⟩
  by_contra hlt
  have h3 := hlo _ (hcl y hy)
  have h4 := hhi _ (hcl y hy)
  have hw := walk σ n ε hcomp y
  have h5 : 2 * ε y - 1 = 0 := by omega
  omega

/-- The `σ`-orbit of `j0` as a finset. -/
noncomputable def orbit [Fintype I] (j0 : I) : Finset I := by
  classical
  exact Finset.univ.filter (fun x => ∃ k : ℕ, (⇑σ)^[k] j0 = x)

theorem mem_orbit [Fintype I] (j0 x : I) :
    x ∈ orbit σ j0 ↔ ∃ k : ℕ, (⇑σ)^[k] j0 = x := by
  classical
  simp [orbit]

theorem orbit_nonempty [Fintype I] (j0 : I) : (orbit σ j0).Nonempty :=
  ⟨j0, (mem_orbit σ j0 j0).mpr ⟨0, rfl⟩⟩

theorem orbit_closed [Fintype I] (j0 : I) : ∀ x ∈ orbit σ j0, σ x ∈ orbit σ j0 := by
  intro x hx
  obtain ⟨k, rfl⟩ := (mem_orbit σ j0 x).mp hx
  exact (mem_orbit σ j0 _).mpr ⟨k + 1, Function.iterate_succ_apply' _ _ _⟩

-- Scope: for every σ-orbit O, a_O = min r and c_O = max r satisfy
-- a_O + c_O = n and b_O = c_O - a_O ≥ 1.
theorem orbit_extrema [Fintype I] (hcomp : ∀ j, ε ((⇑σ)^[n] j) = 1 - ε j) (j0 : I) :
    rmin σ n ε (orbit σ j0) (orbit_nonempty σ j0)
        + rmax σ n ε (orbit σ j0) (orbit_nonempty σ j0) = n ∧
      1 ≤ rmax σ n ε (orbit σ j0) (orbit_nonempty σ j0)
        - rmin σ n ε (orbit σ j0) (orbit_nonempty σ j0) :=
  extrema_closed σ n ε hcomp _ _ (orbit_closed σ j0)

end IncidenceWalk

#print axioms IncidenceWalk.walk
#print axioms IncidenceWalk.complement
#print axioms IncidenceWalk.extrema_closed
#print axioms IncidenceWalk.orbit_extrema
