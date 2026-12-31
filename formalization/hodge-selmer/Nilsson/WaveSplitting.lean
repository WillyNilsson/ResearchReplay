module

public import Nilsson.WaveCone

/-! The direct-summand and direct-sum arguments for the two different
operators in the subdivision formula eq:split of bridge.tex. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wave
open Module LinearMap
variable {U V W : Type*} [AddCommGroup U] [Module ℝ U]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

lemma power_intertwines (S : End ℝ U) (T : End ℝ V) (f : U →ₗ[ℝ] V)
    (comm : ∀ x, f (S x) = T (f x)) (n : ℕ) (x : U) : f ((S^n) x) = (T^n) (f x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [step_pow,comm,ih,step_pow]

/-- Wave hard Lefschetz passes to any split graded summand. -/
def Axis.retract (Y : Axis V) (G : ℤ → Submodule ℝ U) (N : End ℝ U)
    (f : U →ₗ[ℝ] V) (p : V →ₗ[ℝ] U) (left : ∀ x, p (f x) = x)
    (fin : ∀ a x, x ∈ G a → f x ∈ Y.G a)
    (pin : ∀ a y, y ∈ Y.G a → p y ∈ G a)
    (fn : ∀ x, f (N x) = Y.E (f x)) (pn : ∀ y, p (Y.E y) = N (p y)) :
    Axis U where
  G := G
  E := N
  total := by
    apply top_unique
    intro x _
    rw [← left x]
    exact Y.grade_induction (P := fun y => p y ∈ ⨆ a, G a) _
      (by simp) (fun u v hu hv => by rw [map_add]; exact add_mem hu hv)
      (fun a y hy => Submodule.mem_iSup_of_mem a (pin _ _ hy))
  bounded := by
    obtain ⟨k,hk⟩ := Y.bounded
    refine ⟨k,fun n hn => le_bot_iff.mp ?_⟩
    intro x hx
    have h := fin _ _ hx
    rw [hk n hn,Submodule.mem_bot] at h
    rw [← left x,h,map_zero]
    exact zero_mem _
  lower a x hx := by
    have h := pin _ _ (Y.lower _ _ (fin _ _ hx))
    rwa [← fn,left] at h
  hard n := by
    refine ⟨?_,?_,?_⟩
    · intro x hx
      have h := pin _ _ ((Y.hard n).mapsTo (fin _ _ hx))
      rwa [← power_intertwines _ _ _ fn,left] at h
    · intro x hx y hy he
      have h : f x = f y := by
        apply (Y.hard n).injOn (fin _ _ hx) (fin _ _ hy)
        rw [← power_intertwines _ _ _ fn,← power_intertwines _ _ _ fn,he]
      exact (show Function.LeftInverse p f from left).injective h
    intro x hx
    obtain ⟨y,hy,e⟩ := (Y.hard n).surjOn (fin _ _ hx)
    exact ⟨p y,pin _ _ hy,by rw [← power_intertwines _ _ _ pn,e,left]⟩

variable {X : Axis V} {ψ : Pairing V} {P : Panel X ψ}
variable {X' : Axis W} {ψ' : Pairing W} {Q : Panel X' ψ'}

/-- Simultaneous vanishing propagates up any further subdivision if it
propagates over the current step. This composes without a dimension bound. -/
def Detection.precompose {null : V → Prop} {null' : W → Prop}
    (d : Detection Q null' U) (f : V →ₗ[ℝ] W)
    (hi : Function.Injective f) (hg : ∀ b x, x ∈ P.G b → f x ∈ Q.G b)
    (hf : ∀ x, null x → null' (f x)) : Detection P null U where
  model := d.model
  pull := d.pull ∘ₗ f
  inj := d.inj.comp hi
  degree b x hx := d.degree b _ (hg b x hx)
  kill x hx := d.kill _ (hf x hx)

/-- Start detection at a globally supported class. Its coefficients need
no sign assumption for detection alone. -/
def Detection.terminal {I : Type*} [Fintype I] {F : I → Type*}
    [∀ i, AddCommGroup (F i)] [∀ i, Module ℝ (F i)]
    (r : ∀ i, Ray P (F i)) (c : I → ℝ) (hs : Supported r c)
    (Y : Axis V) (hg : Y.G = P.G) (he : Y.E = P.L) :
    Detection P (fun x => ∀ i, (r i).R x = 0) V where
  model := Y
  pull := LinearMap.id
  inj := Function.injective_id
  degree b x hx := by rw [hg]; exact hx
  kill x hx := by rw [he,LinearMap.id_apply,hs]; simp [hx]

/-- The nonexceptional embedding with the pullback class at the endpoint. -/
structure Inclusion (P : Panel X ψ) (Q : Panel X' ψ') where
  f : V →ₗ[ℝ] W
  inj : Function.Injective f
  wave : ∀ x, f (X.E x) = X'.E (f x)
  cup : ∀ x, f (P.L x) = Q.L (f x)
  first : ∀ a x, x ∈ X.G a → f x ∈ X'.G a
  second : ∀ b x, x ∈ P.G b → f x ∈ Q.G b
  pair : ∀ x y, ψ' (f x) (f y) = ψ x y

/-- After the shift of both geometric degrees by one, the center of
codimension two has the same second weight. No sign hypothesis on the
exceptional summand is needed for the hard Lefschetz step. -/
structure Splitting (j : Inclusion P Q) (Z : Axis U) where
  e : U →ₗ[ℝ] W
  cup : ∀ z, e (Z.E z) = Q.L (e z)
  independent : ∀ x z, j.f x + e z = 0 → x = 0 ∧ z = 0
  surj : ∀ b w, w ∈ Q.G b → ∃ x ∈ P.G b, ∃ z ∈ Z.G b, j.f x + e z = w

theorem Splitting.at_zero [FiniteDimensional ℝ V] {j : Inclusion P Q} {Z : Axis U}
    (sp : Splitting j Z) (hx : Compatible X ψ) (hs : Separates ψ)
    (hp : P.PrimInjective) : Q.PrimInjective := by
  intro m n w _ hg he
  obtain ⟨x,hx',z,hz,rfl⟩ := sp.surj n _ hg
  rw [map_add,← power_intertwines _ _ _ j.cup,← power_intertwines _ _ _ sp.cup] at he
  obtain ⟨a,b⟩ := sp.independent _ _ he
  have xz := (P.hard hx hs hp n).injOn hx' (zero_mem _) (a.trans (map_zero _).symm)
  have zz := (Z.hard n).injOn hz (zero_mem _) (b.trans (map_zero _).symm)
  rw [xz,zz,map_zero,map_zero,add_zero]

end Nilsson.Wave
