import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# LinkingFrobenius

Abstract form of the torsion-sensitive pairing argument: a biadditive pairing
`B : M →+ N →+ C` inducing an additive equivalence `e : N ≃+ (M →+ C)`
(meaning `e y x = B x y`), an automorphism `f` of `M`, an endomorphism `g`
of `N`, an automorphism `σ` of `C` and an integer `p` with
`B (f x) (g y) = p • σ (B x y)`.

We construct the contragredient automorphism `h` of `N` with
`B (f x) (h y) = σ (B x y)`, prove its uniqueness, prove `g = p • h`,
`p • g = p^2 • h` and `g^[n] = p^n • h^[n]`.
No torsion-freeness of `C` and no cancellation of `p` is used, and
`g` is never claimed to be invertible.
-/

namespace LinkingFrobenius

variable {M N C : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup C]

/-- Evaluation at a point, as an additive homomorphism. -/
def evalHom (x : M) : (M →+ C) →+ C where
  toFun φ := φ x
  map_zero' := rfl
  map_add' _ _ := rfl

lemma zsmul_hom_apply (p : ℤ) (φ : M →+ C) (x : M) : (p • φ) x = p • φ x := by
  exact map_zsmul (evalHom x) p φ

/-- The contragredient automorphism: `h y` is the element corresponding to
`x ↦ σ (e y (f⁻¹ x))`. -/
def contra (e : N ≃+ (M →+ C)) (f : M ≃+ M) (σ : C ≃+ C) : N ≃+ N where
  toFun y := e.symm ((σ.toAddMonoidHom.comp (e y)).comp f.symm.toAddMonoidHom)
  invFun y := e.symm ((σ.symm.toAddMonoidHom.comp (e y)).comp f.toAddMonoidHom)
  left_inv := by
    intro y
    apply e.injective
    ext x
    simp
  right_inv := by
    intro y
    apply e.injective
    ext x
    simp
  map_add' := by
    intro a b
    apply e.injective
    ext x
    simp

lemma contra_apply (e : N ≃+ (M →+ C)) (f : M ≃+ M) (σ : C ≃+ C) (y : N) (x : M) :
    e (contra e f σ y) x = σ (e y (f.symm x)) := by
  change e (e.symm ((σ.toAddMonoidHom.comp (e y)).comp f.symm.toAddMonoidHom)) x = _
  rw [AddEquiv.apply_symm_apply]
  rfl

/-- Defining property of the contragredient `h`. -/
theorem pair_contra (B : M →+ N →+ C) (e : N ≃+ (M →+ C))
    (he : ∀ x y, e y x = B x y) (f : M ≃+ M) (σ : C ≃+ C) (x : M) (y : N) :
    B (f x) (contra e f σ y) = σ (B x y) := by
  rw [← he (f x) (contra e f σ y), contra_apply, AddEquiv.symm_apply_apply, he]

/-- Uniqueness of the contragredient. -/
theorem contra_unique (B : M →+ N →+ C) (e : N ≃+ (M →+ C))
    (he : ∀ x y, e y x = B x y) (f : M ≃+ M) (σ : C ≃+ C) (h' : N → N)
    (hh' : ∀ x y, B (f x) (h' y) = σ (B x y)) (y : N) :
    h' y = contra e f σ y := by
  apply e.injective
  ext x
  obtain ⟨x', rfl⟩ : ∃ x', f x' = x := ⟨f.symm x, f.apply_symm_apply x⟩
  rw [he, he, hh', pair_contra B e he]

/-- Scope: main identity `g = p • h`, without any cancellation in `C`. -/
theorem g_eq_smul_contra (B : M →+ N →+ C) (e : N ≃+ (M →+ C))
    (he : ∀ x y, e y x = B x y) (f : M ≃+ M) (g : N →+ N) (σ : C ≃+ C) (p : ℤ)
    (hg : ∀ x y, B (f x) (g y) = p • σ (B x y)) (y : N) :
    g y = p • contra e f σ y := by
  apply e.injective
  ext x
  obtain ⟨x', rfl⟩ : ∃ x', f x' = x := ⟨f.symm x, f.apply_symm_apply x⟩
  rw [map_zsmul e p (contra e f σ y), zsmul_hom_apply, he, he, hg, pair_contra B e he]

/-- Scope: `F = p • g = p^2 • h` pointwise. -/
theorem frob_eq (B : M →+ N →+ C) (e : N ≃+ (M →+ C))
    (he : ∀ x y, e y x = B x y) (f : M ≃+ M) (g : N →+ N) (σ : C ≃+ C) (p : ℤ)
    (hg : ∀ x y, B (f x) (g y) = p • σ (B x y)) (y : N) :
    p • g y = (p ^ 2) • contra e f σ y := by
  rw [g_eq_smul_contra B e he f g σ p hg, smul_smul, sq]

/-- Scope: formula for every iterate, `g^[n] = p^n • h^[n]`. -/
theorem iterate_eq (B : M →+ N →+ C) (e : N ≃+ (M →+ C))
    (he : ∀ x y, e y x = B x y) (f : M ≃+ M) (g : N →+ N) (σ : C ≃+ C) (p : ℤ)
    (hg : ∀ x y, B (f x) (g y) = p • σ (B x y)) (n : ℕ) (y : N) :
    (⇑g)^[n] y = (p ^ n) • (⇑(contra e f σ))^[n] y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      g_eq_smul_contra B e he f g σ p hg, map_zsmul (contra e f σ), smul_smul]
    congr 1
    ring

#print axioms LinkingFrobenius.pair_contra
#print axioms LinkingFrobenius.contra_unique
#print axioms LinkingFrobenius.g_eq_smul_contra
#print axioms LinkingFrobenius.frob_eq
#print axioms LinkingFrobenius.iterate_eq

end LinkingFrobenius
