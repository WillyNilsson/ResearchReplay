module

public import Nilsson.FourMainPrefix

/-! # Dual slots, self-duality and the half-spin comparison -/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain.Column

universe u
variable {G K I : Type*} [Group G] [Field K]
  {C : CM G K I} {X Y : Column G K}

structure Pair (C : CM G K I) (X Y : Column G K) where
  q : X.V →ₗ[K] Y.V →ₗ[K] K
  nonzero : ∃ x y, q x y ≠ 0
  b : I → ℤ
  parity : ∀ i, Allowed 2 (b i)
  test : C.Test 2 b fun g z => ∀ x y, (z:K) * q x y = q (X.act g x) (Y.act g y)

theorem Pair.action (p : Pair C X Y) {g : G} (hg : C.trivial g) (x : X.V) (y : Y.V) :
    p.q (X.act g x) (Y.act g y) = p.q x y := by
  simpa using (p.test.two (n := 2) le_rfl p.parity hg x y).symm

theorem Pair.dual (p : Pair C X Y) {g : G} {z w : Kˣ} (hg : C.trivial g)
    (hx : X.Scalar g z) (hy : Y.Scalar g w) : z * w = 1 := by
  obtain ⟨x,y,h⟩ := p.nonzero
  have he := p.action hg x y
  rw [hx,hy,map_smul p.q,LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc] at he
  apply Units.ext
  rw [Units.val_mul,Units.val_one]
  exact mul_right_cancel₀ h (he.trans (one_mul _).symm)

theorem Pair.square (p : Pair C X X) {g : G} {z : Kˣ} (hg : C.trivial g)
    (hx : X.Scalar g z) : z^2 = 1 := by rw [pow_two,p.dual hg hx hx]

/-- Pull a nonzero quadratic pairing back through a surjective
tensor map. Its value need not be nonzero on any repeated input. -/
theorem quartic {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W] (f : V →ₗ[K] V →ₗ[K] W)
    (span : Submodule.span K (Set.range fun v : V × V => f v.1 v.2) = ⊤)
    (q : W →ₗ[K] W →ₗ[K] K) (hn : ∃ x y, q x y ≠ 0) :
    ∃ a b c d, q (f a b) (f c d) ≠ 0 := by
  by_contra! h
  have hh : q = 0 := by
    apply LinearMap.ext_on_range span
    rintro ⟨a,b⟩
    apply LinearMap.ext_on_range span
    rintro ⟨c,d⟩
    exact h a b c d
  obtain ⟨x,y,hxy⟩ := hn
  exact hxy (by rw [hh]; rfl)

/-- f is obtained from Clifford multiplication with target the
dual vector module W. Take two copies of X and two of Y with
opposite inactive signs. The active scalar parts are zero. -/
structure Spin (C : CM G K I) (X : Column.{_,_,u} G K) where
  Y : Column.{_,_,u} G K
  change : Version C X Y
  W : Type u
  [add : AddCommGroup W]
  [mod : Module K W]
  f : X.V →ₗ[K] X.V →ₗ[K] W
  span : Submodule.span K (Set.range fun v : X.V × X.V => f v.1 v.2) = ⊤
  q : W →ₗ[K] W →ₗ[K] K
  nonzero : ∃ x y, q x y ≠ 0
  shift : I → ℤ
  test : C.Test 0 (fun i => -(shift i + shift i + -shift i + -shift i))
    fun g z => ∀ a b c d, (z:K) * q (f a b) (f c d) =
      q (f (X.act g a) (X.act g b))
        (f (change.e.symm (Y.act g (change.e c))) (change.e.symm (Y.act g (change.e d))))

attribute [instance] Spin.add Spin.mod

theorem Spin.action (p : Spin C X) {g : G} (hg : C.trivial g) (a b c d : X.V) :
    p.q (p.f (X.act g a) (X.act g b)) (p.f (X.act g c) (X.act g d)) =
      p.q (p.f a b) (p.f c d) := by
  simpa [p.change.action hg] using (p.test.fourth (by intro i; omega) hg a b c d).symm

/-- Lemma spin including the central restriction in the proof of
Theorem main. -/
theorem Spin.fourth (p : Spin C X) {g : G} {z : Kˣ} (hg : C.trivial g)
    (hx : X.Scalar g z) : z^4 = 1 := by
  obtain ⟨a,b,c,d,h⟩ := quartic p.f p.span p.q p.nonzero
  have he := p.action hg a b c d
  unfold Scalar at hx
  simp only [hx,map_smul,LinearMap.smul_apply,smul_eq_mul,← mul_assoc] at he
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,Units.val_one,show (z:K)^4 = z.val*z.val*z.val*z.val by
    rw [show 4 = 3+1 from rfl, pow_succ, show 3 = 2+1 from rfl,pow_succ,pow_two]]
  exact mul_right_cancel₀ h (he.trans (one_mul _).symm)

end Nilsson.FourMain.Column

#print axioms Nilsson.FourMain.Column.Pair.dual
#print axioms Nilsson.FourMain.Column.quartic
#print axioms Nilsson.FourMain.Column.Spin.action
#print axioms Nilsson.FourMain.Column.Spin.fourth
