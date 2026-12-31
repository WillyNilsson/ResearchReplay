import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace OddStableImage

open Module

variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Part 1: if `S : U → V` carries `E ≤ U` into `F ≤ V`, then the rank loss
`dim U - rank S` is at least `dim E - dim F`. -/
theorem rank_loss_ge (S : U →ₗ[K] V) (E : Submodule K U) (F : Submodule K V)
    (hSF : E.map S ≤ F) :
    (finrank K E : ℤ) - finrank K F ≤
      (finrank K U : ℤ) - finrank K (LinearMap.range S) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker S
  let T : E →ₗ[K] V := S.domRestrict E
  have h2 := LinearMap.finrank_range_add_finrank_ker T
  have hle : LinearMap.range T ≤ F := by
    rintro _ ⟨x, rfl⟩
    exact hSF ⟨x.1, x.2, rfl⟩
  have h3 : finrank K (LinearMap.range T) ≤ finrank K F := Submodule.finrank_mono hle
  have hinj : finrank K (LinearMap.ker T) ≤ finrank K (LinearMap.ker S) := by
    let g : LinearMap.ker T →ₗ[K] LinearMap.ker S :=
      LinearMap.codRestrict (LinearMap.ker S) (E.subtype.comp (LinearMap.ker T).subtype)
        (fun x => by
          have hx := x.2
          rw [LinearMap.mem_ker] at hx ⊢
          exact hx)
    apply LinearMap.finrank_le_finrank_of_injective (f := g)
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    have := congrArg Subtype.val hxy
    exact this
  omega

/-- Part 2: from `b_i = c_i + I_i + I_{i+a}`, symmetry of `b` and `c` about `N`
(degree `2N`), and vanishing of `I` outside `0..2N`, one gets `I_{2N-r} = I_{r+a}`. -/
theorem image_symm (a N : ℤ) (ha : 0 < a) (hN : 0 ≤ N) (b c I : ℤ → ℤ)
    (hb : ∀ i, b i = c i + I i + I (i + a))
    (hbs : ∀ i, b i = b (2 * N - i))
    (hcs : ∀ i, c i = c (2 * N - i))
    (hI : ∀ i, (i < 0 ∨ 2 * N < i) → I i = 0) :
    ∀ r, I (2 * N - r) = I (r + a) := by
  have hrec : ∀ r, I (2 * N - r) - I (r + a)
      = -(I (2 * N - (r - a)) - I ((r - a) + a)) := by
    intro r
    have h1 := hb r
    have h2 := hb (2 * N - r)
    have h3 := hbs r
    have h4 := hcs r
    have e1 : 2 * N - (r - a) = 2 * N - r + a := by ring
    have e2 : r - a + a = r := by ring
    rw [e1, e2]
    linarith
  have base : ∀ r, r < -a → I (2 * N - r) - I (r + a) = 0 := by
    intro r hr
    rw [hI (2 * N - r) (Or.inr (by linarith)), hI (r + a) (Or.inl (by linarith))]
    ring
  have ind : ∀ n : ℕ, ∀ r, r < (n : ℤ) - a → I (2 * N - r) - I (r + a) = 0 := by
    intro n
    induction n with
    | zero =>
      intro r hr
      push_cast at hr
      exact base r (by linarith)
    | succ k ih =>
      intro r hr
      rw [hrec r, ih (r - a) (by push_cast at hr; omega)]
      ring
  intro r
  have := ind (r + a + 1).toNat r (by omega)
  linarith

/-- Combined theorem: under the hypotheses of formula (2), `I_{2N-r} = I_{r+a}` for all `r`,
and any map `S` carrying a subspace of dimension `I_{2N-r}` into one of dimension `I_r`
has rank loss at least `I_{r+a} - I_r`. -/
theorem main (a N : ℤ) (ha : 0 < a) (hN : 0 ≤ N) (b c I : ℤ → ℤ)
    (hb : ∀ i, b i = c i + I i + I (i + a))
    (hbs : ∀ i, b i = b (2 * N - i))
    (hcs : ∀ i, c i = c (2 * N - i))
    (hI : ∀ i, (i < 0 ∨ 2 * N < i) → I i = 0)
    (r : ℤ) (S : U →ₗ[K] V) (E : Submodule K U) (F : Submodule K V)
    (hSF : E.map S ≤ F)
    (hE : (finrank K E : ℤ) = I (2 * N - r)) (hF : (finrank K F : ℤ) = I r) :
    (∀ s, I (2 * N - s) = I (s + a)) ∧
      I (r + a) - I r ≤ (finrank K U : ℤ) - finrank K (LinearMap.range S) := by
  have hsym := image_symm a N ha hN b c I hb hbs hcs hI
  refine ⟨hsym, ?_⟩
  have h := rank_loss_ge S E F hSF
  rw [hE, hF, hsym r] at h
  exact h

end OddStableImage

#print axioms OddStableImage.rank_loss_ge
#print axioms OddStableImage.image_symm
#print axioms OddStableImage.main
