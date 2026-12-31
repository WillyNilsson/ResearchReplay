module

public import Nilsson.FourMainColumn
public import Nilsson.FourMainSpectrum

/-!
# Four-slot prefixes and versions

The bilinear map is required to span, so this also treats
the surjective exterior multiplication in Lemma wedge.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourMain.Column

variable {G K I : Type*} [Group G] [Field K]
  {C : CM G K I} {X Y Z : Column G K}

structure Version (C : CM G K I) (X Y : Column G K) where
  e : X.V ≃ₗ[K] Y.V
  b : I → ℤ
  parity : ∀ i, Allowed 2 (b i)
  test : C.Test 2 b fun g z => ∀ x, (z:K) • Y.act g (e x) = e (X.act g x)

theorem Version.action (e : Version C X Y) {g : G} (hg : C.trivial g) (x : X.V) :
    Y.act g (e.e x) = e.e (X.act g x) := by
  simpa using e.test.two (n := 2) le_rfl e.parity hg x

theorem Version.scalar (e : Version C X Y) {g : G} {z : Kˣ} (hg : C.trivial g)
    (hx : X.Scalar g z) : Y.Scalar g z := by
  intro y
  obtain ⟨x,rfl⟩ := e.e.surjective y
  rw [e.action hg,hx,map_smul]

theorem Version.fix (e : Version C X Y) {g : G} (hg : C.trivial g) (hx : X.Fix g) :
    Y.Fix g :=
  (Y.scalar_fix g).mp (e.scalar hg ((X.scalar_fix g).mpr hx))

structure Step (C : CM G K I) (X Y Z : Column G K) where
  f : X.V →ₗ[K] Y.V →ₗ[K] Z.V
  span : Submodule.span K (Set.range fun v : X.V × Y.V => f v.1 v.2) = ⊤
  b : I → ℤ
  unit : ∀ i, b i = 1 ∨ b i = -1
  test : C.Test 1 b fun g z => ∀ x y, (z:K) • Z.act g (f x y) = f (X.act g x) (Y.act g y)

/-- An actual product of two modules with the given weight-one
versions at each embedding. -/
def prefixStep (f : X.V →ₗ[K] Y.V →ₗ[K] Z.V)
    (span : Submodule.span K (Set.range fun v : X.V × Y.V => f v.1 v.2) = ⊤)
    (A B D : I → Spectrum) (b : I → ℤ)
    (weight : ∀ i, (b i:ℚ) = (D i).c - (A i).c - (B i).c)
    (sum : ∀ i, ∀ x ∈ (A i).S, ∀ y ∈ (B i).S, x + y ∈ (D i).S)
    (choose : ∀ i, ¬ (A i).Active → ¬ (B i).Active → (A i).c = (D i).c)
    (test : C.Test 1 b fun g z => ∀ x y,
      (z:K) • Z.act g (f x y) = f (X.act g x) (Y.act g y)) :
    Step C X Y Z where
  f := f
  span := span
  b := b
  test := test
  unit i := (A i).step _ _ (sum i) (choose i) _ (weight i)

theorem Step.action (s : Step C X Y Z) {g : G} (hg : C.trivial g) (x : X.V) (y : Y.V) :
    Z.act g (s.f x y) = s.f (X.act g x) (Y.act g y) := by
  simpa using s.test.three s.unit hg x y

theorem Step.scalar (s : Step C X Y Z) {g : G} {a b : Kˣ} (hg : C.trivial g)
    (hx : X.Scalar g a) (hy : Y.Scalar g b) : Z.Scalar g (a*b) := by
  have he : (Z.act g).toLinearMap = ((a*b:Kˣ):K) • LinearMap.id := by
    apply LinearMap.ext_on_range s.span
    rintro ⟨x,y⟩
    change Z.act g (s.f x y) = ((a*b:Kˣ):K) • s.f x y
    rw [s.action hg,hx,hy,map_smul s.f,LinearMap.smul_apply,map_smul,Units.val_mul,mul_smul]
  exact fun v => LinearMap.congr_fun he v

theorem Step.fix (s : Step C X Y Z) {g : G} (hg : C.trivial g)
    (hx : X.Fix g) (hy : Y.Fix g) : Z.Fix g := by
  have he := s.scalar hg ((X.scalar_fix g).mpr hx) ((Y.scalar_fix g).mpr hy)
  rw [one_mul] at he
  exact (Z.scalar_fix g).mp he

/-- Prefix construction, allowing any number of factors, including
none, and arbitrarily many changes of version. -/
inductive Build (C : CM G K I) (B : Set (Column G K)) : Column G K → Prop
  | leaf (X : Column G K) (h : X ∈ B) : Build C B X
  | unit (X : Column G K) (b : I → ℤ) (parity : ∀ i, Allowed 1 (b i))
      (test : C.Test 3 b fun g z => ∀ x, (z:K) • X.act g x = x) : Build C B X
  | version {X Y : Column G K} (e : Version C X Y) (h : Build C B X) : Build C B Y
  | product {X Y Z : Column G K} (s : Step C X Y Z) (left : Build C B X) (right : Build C B Y) :
      Build C B Z

/-- Proposition prefix, equality on the whole product after matching
the chosen single-factor columns. -/
theorem Build.prefix_fix {B : Set (Column G K)} (e : Build C B X)
    {g : G} (hg : C.trivial g) (hb : ∀ R ∈ B, R.Fix g) : X.Fix g := by
  induction e with
  | leaf X h => exact hb X h
  | unit X b hp ht =>
    intro x
    simpa using ht.two (n := 1) (by decide) hp hg x
  | version e _ ih => exact e.fix hg ih
  | product s _ _ hl hr => exact s.fix hg hl hr

theorem Build.agree {B : Set (Column G K)} (e : Build C B X)
    {g h : G} (hg : C.trivial g) (hh : C.trivial h)
    (hb : ∀ R ∈ B, R.act g = R.act h) : X.act g = X.act h := by
  have fix := e.prefix_fix (C.correct hg hh) (by
    intro R hr x
    rw [map_mul,map_inv,hb R hr,inv_mul_cancel]
    rfl)
  have he : X.act (h⁻¹ * g) = 1 := LinearEquiv.ext fix
  rwa [map_mul,map_inv,inv_mul_eq_one,eq_comm] at he

end Nilsson.FourMain.Column

#print axioms Nilsson.FourMain.Column.Version.scalar
#print axioms Nilsson.FourMain.Column.Step.scalar
#print axioms Nilsson.FourMain.Column.Build.prefix_fix
#print axioms Nilsson.FourMain.Column.Build.agree
