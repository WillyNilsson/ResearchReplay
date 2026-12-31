module

public import Nilsson.WaveSubdivision

/-! Transport to (p,q) conventions, including the trace sign in eq:HR.
The comparison isomorphism and the trace identity eq:pair are geometric
inputs. The wave reflection theorem does not require the cup action. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wave
open Module LinearMap
variable {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]

theorem row_reflect {X : Axis V} {S : Submodule ℝ V} (h : X.Stable S) (m : ℕ) :
    Set.BijOn (⇑(X.E^m)) (↑(X.G m ⊓ S) : Set V) (↑(X.G (-(m:ℤ)) ⊓ S) : Set V) := by
  refine ⟨fun x hx => ⟨(X.hard m).mapsTo hx.1,h.down_pow hx.2 _⟩,
    fun x hx y hy => (X.hard m).injOn hx.1 hy.1,?_⟩
  intro x hx
  obtain ⟨y,hy,hg,e⟩ := h.up m _ hx.2 hx.1
  exact ⟨y,⟨hg,hy⟩,e⟩

theorem transport_bij (f : U ≃ₗ[ℝ] V) (N : End ℝ U) (E : End ℝ V)
    (mode : ∀ x, f (N x) = E (f x)) (m : ℕ) (A B : Submodule ℝ U)
    (S R : Submodule ℝ V) (left : ∀ x, x ∈ A ↔ f x ∈ S)
    (right : ∀ x, x ∈ B ↔ f x ∈ R)
    (bij : Set.BijOn (⇑(E^m)) (S : Set V) (R : Set V)) :
    Set.BijOn (⇑(N^m)) (A : Set U) (B : Set U) := by
  have move (x : U) : f ((N^m) x) = (E^m) (f x) :=
    power_intertwines _ _ f.toLinearMap mode m x
  refine ⟨?_,?_,?_⟩
  · intro x hx
    apply (right _).mpr
    rw [move]
    exact bij.mapsTo ((left _).mp hx)
  · intro x hx y hy he
    apply f.injective
    apply bij.injOn ((left _).mp hx) ((left _).mp hy)
    rw [← move,← move,he]
  intro y hy
  obtain ⟨z,hz,he⟩ := bij.surjOn ((right _).mp hy)
  refine ⟨f.symm z,(left _).mpr ?_,f.injective ?_⟩
  · rwa [f.apply_symm_apply]
  rw [move,f.apply_symm_apply,he]

structure Coordinates (d : ℕ) (H : ℕ → ℕ → Submodule ℝ U) (N : End ℝ U)
    (X : Axis V) (G : ℤ → Submodule ℝ V) where
  f : U ≃ₗ[ℝ] V
  wave : ∀ x, f (N x) = X.E (f x)
  cell : ∀ p q x, x ∈ H p q ↔ f x ∈ X.G ((p:ℤ)-q) ⊓ G ((d:ℤ)-p-q)

variable {d : ℕ} {H : ℕ → ℕ → Submodule ℝ U} {N L : End ℝ U}
variable {X Y : Axis V} {G : ℤ → Submodule ℝ V}

theorem Coordinates.wave_iso (c : Coordinates d H N X G) (stable : ∀ b, X.Stable (G b))
    (p q : ℕ) (hp : q ≤ p) :
    Set.BijOn (⇑(N^(p-q))) (H p q : Set U) (H q p : Set U) := by
  refine transport_bij c.f N X.E c.wave _ _ _ _ _ ?_ ?_
    (row_reflect (stable ((d:ℤ)-p-q)) (p-q))
  · intro x
    rw [c.cell,show (↑(p-q:ℕ):ℤ) = (p:ℤ)-q by omega]
  intro x
  rw [c.cell,show (q:ℤ)-p = -↑(p-q:ℕ) by omega,show (d:ℤ)-q-p = (d:ℤ)-p-q by omega]

theorem Coordinates.cup_iso (c : Coordinates d H N X Y.G) (g : Along Y X)
    (cup : ∀ x, c.f (L x) = Y.E (c.f x)) (p q : ℕ) (hp : p+q ≤ d) :
    Set.BijOn (⇑(L^(d-p-q))) (H p q : Set U) (H (d-q) (d-p) : Set U) := by
  refine transport_bij c.f L Y.E cup _ _ _ _ _ ?_ ?_
    (row_reflect (g.stable ((p:ℤ)-q)) (d-p-q))
  · intro x
    rw [c.cell,show (↑(d-p-q:ℕ):ℤ) = (d:ℤ)-p-q by omega,inf_comm]
  intro x
  rw [c.cell,show (↑(d-q:ℕ):ℤ)-↑(d-p:ℕ) = (p:ℤ)-q by omega,
    show (d:ℤ)-↑(d-q:ℕ)-↑(d-p:ℕ) = -↑(d-p-q:ℕ) by omega,inf_comm]

def primitiveAt (d p q : ℕ) (H : ℕ → ℕ → Submodule ℝ U) (N L : End ℝ U) :=
  H p q ⊓ ker (N^(p-q+1)) ⊓ ker (L^(d-p-q+1))

def signedForm (d p q : ℕ) (τ : Pairing U) (N L : End ℝ U) : Pairing U :=
  (-1:ℝ)^(q+(p-q)*(p-q-1)/2) • τ.compl₂ (N^(p-q) * L^(d-p-q))

structure Comparison (d : ℕ) (H : ℕ → ℕ → Submodule ℝ U)
    (N L : End ℝ U) (τ : Pairing U) (X Y : Axis V) (ψ : Pairing V)
    extends Coordinates d H N X Y.G where
  cup : ∀ x, f (L x) = Y.E (f x)
  bracket : Pairing V
  sign : ∀ p q, p+q ≤ d → ∀ x ∈ H p q, ∀ y ∈ H (d-p) (d-q),
    ψ (f x) (f y) = (-1:ℝ)^q * bracket (f x) (f y)
  pair : ∀ p q, q ≤ p → p+q ≤ d → ∀ x ∈ H p q, ∀ y ∈ H (d-p) (d-q),
    τ x y = (-1:ℝ)^((p-q)*(p-q-1)/2) * bracket (f x) (f y)

variable {τ : Pairing U} {ψ : Pairing V}

namespace Comparison
variable (c : Comparison d H N L τ X Y ψ)
include c

theorem primitive (p q : ℕ) (hp : q ≤ p) (hd : p+q ≤ d)
    {x : U} (hx : x ∈ primitiveAt d p q H N L) :
    c.f x ∈ X.prim (p-q) ⊓ Y.prim (d-p-q) := by
  have hh := (c.cell _ _ x).mp hx.1.1
  rw [show (p:ℤ)-q = ↑(p-q:ℕ) by omega,show (d:ℤ)-p-q = ↑(d-p-q:ℕ) by omega] at hh
  refine ⟨⟨hh.1,mem_ker.mpr ?_⟩,⟨hh.2,mem_ker.mpr ?_⟩⟩
  · exact (power_intertwines _ _ c.f.toLinearMap c.wave _ x).symm.trans
      ((congrArg c.f (mem_ker.mp hx.1.2)).trans (map_zero c.f))
  exact (power_intertwines _ _ c.f.toLinearMap c.cup _ x).symm.trans
    ((congrArg c.f (mem_ker.mp hx.2)).trans (map_zero c.f))

theorem signed (a : Along X Y) (b : Along Y X)
    (p q : ℕ) (hp : q ≤ p) (hd : p+q ≤ d)
    (x : U) (hx : x ∈ H p q) (y : U) (hy : y ∈ H p q) :
    signedForm d p q τ N L x y = twist X Y ψ (p-q) (d-p-q) (c.f x) (c.f y) := by
  have hz := (c.cup_iso b c.cup _ _ hd).mapsTo hy
  have hz' := (c.wave_iso a.stable (d-q) (d-p) (by omega)).mapsTo hz
  rw [show d-q-(d-p) = p-q by omega] at hz'
  have en (m : ℕ) (z : U) : (X.E^m) (c.f z) = c.f ((N^m) z) :=
    (power_intertwines _ _ c.f.toLinearMap c.wave _ _).symm
  have el (n : ℕ) (z : U) : (Y.E^n) (c.f z) = c.f ((L^n) z) :=
    (power_intertwines _ _ c.f.toLinearMap c.cup _ _).symm
  change (-1:ℝ)^(q+(p-q)*(p-q-1)/2) * τ x ((N^(p-q)) ((L^(d-p-q)) y)) =
    ψ (c.f x) ((X.E^(p-q)) ((Y.E^(d-p-q)) (c.f y)))
  rw [el,en,c.sign p q hd x hx _ hz',c.pair p q hp hd x hx _ hz',pow_add,
    mul_assoc,← mul_assoc ((-1:ℝ)^((p-q)*(p-q-1)/2)),sign_square,one_mul]

theorem hr (a : Along X Y) (b : Along Y X) (pos : Polarized X Y ψ)
    (p q : ℕ) (hp : q ≤ p) (hd : p+q ≤ d) :
    Positive (signedForm d p q τ N L) (primitiveAt d p q H N L) := by
  constructor
  · intro x hx y hy
    rw [c.signed a b p q hp hd x hx.1.1 y hy.1.1,c.signed a b p q hp hd y hy.1.1 x hx.1.1]
    exact (pos _ _).sym _ (c.primitive p q hp hd hx) _ (c.primitive p q hp hd hy)
  intro x hx ne
  rw [c.signed a b p q hp hd x hx.1.1 x hx.1.1]
  exact (pos _ _).pos _ (c.primitive p q hp hd hx)
    (fun e => ne (c.f.injective (e.trans (map_zero c.f).symm)))

end Comparison

/-- All three conclusions of th:hl expressed on bidegrees. -/
def Conclusions (d : ℕ) (H : ℕ → ℕ → Submodule ℝ U) (N L : End ℝ U) (τ : Pairing U) :=
  (∀ p q : ℕ, q ≤ p → Set.BijOn (⇑(N^(p-q))) (H p q : Set U) (H q p : Set U)) ∧
  (∀ p q : ℕ, p+q ≤ d →
    Set.BijOn (⇑(L^(d-p-q))) (H p q : Set U) (H (d-q) (d-p) : Set U)) ∧
  ∀ p q : ℕ, q ≤ p → p+q ≤ d → Positive (signedForm d p q τ N L) (primitiveAt d p q H N L)

theorem Comparison.conclusions (c : Comparison d H N L τ X Y ψ)
    (a : Along X Y) (b : Along Y X) (pos : Polarized X Y ψ) : Conclusions d H N L τ :=
  ⟨c.wave_iso a.stable,c.cup_iso b c.cup,c.hr a b pos⟩

end Nilsson.Wave
