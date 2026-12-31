module

public import Nilsson.FourSharpLower

/-!
# Persistence through multiplication by polarization powers

The coefficient test projects to weight zero. This projection
commutes with antisymmetrization and with multiplication by an
invariant polarization power. Hard Lefschetz is used only for
injectivity on the alternating subspace.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FourSharp

open Function Finset Equiv
open scoped Classical

variable {K I : Type*} [Field K] {U V : Type} [Fintype U] [Fintype V]

def project (w : I → ℤ) (A : Tensor K I U) : Tensor K I U :=
  fun x => if weight w x = 0 then A x else 0

def Skew (A : Tensor K I U) := ∀ (σ : Perm U) (x : U → I),
  A (x ∘ σ) = ((σ.sign : ℤ) : K) * A x

theorem project_skew (w : I → ℤ) {A : Tensor K I U} (h : Skew A) : Skew (project w A) := by
  intro σ x
  have he : weight w (x ∘ σ) = weight w x := Equiv.sum_comp σ (fun i => w (x i))
  simp only [project,he,h σ x]
  split <;> simp

theorem project_eq {A : Tensor K I U} {w : I → ℤ} :
    project w A = A ↔ Supported w ⊥ A := by
  constructor
  · intro h x hx
    change weight w x = 0
    by_contra hn
    exact hx ((congrFun h x).symm.trans (ite_eq_right hn))
  intro h
  funext x
  unfold project
  split
  · rfl
  next hn => exact Eq.symm (by by_contra hx; exact hn (h x hx))

/-- The coefficient family includes any convention for the constant
and the sign in the alternating cup product. -/
def cup (c : Perm (U ⊕ V) → K) (B : Tensor K I V) (A : Tensor K I U) :
    Tensor K I (U ⊕ V) :=
  fun x => ∑ σ, c σ * tensor A B (x ∘ σ)

theorem project_cup {w : I → ℤ} (c : Perm (U ⊕ V) → K) {B : Tensor K I V}
    (hb : Supported w ⊥ B) (A : Tensor K I U) :
    project w (cup c B A) = cup c B (project w A) := by
  funext x
  unfold project cup
  rw [ite_sum_zero]
  apply sum_congr rfl
  intro σ _
  let y := (x ∘ σ) ∘ Sum.inl
  let z := (x ∘ σ) ∘ Sum.inr
  by_cases hn : B z = 0
  · change (if _ then c σ * (A y * B z) else 0) = c σ * (_ * B z)
    simp [hn]
  have hw : weight w z = 0 := hb _ hn
  have he : weight w x = weight w y := by
    have hh : weight w (x ∘ σ) = weight w x := Equiv.sum_comp σ (fun i => w (x i))
    rw [← hh,weight,Fintype.sum_sum_type]
    change weight w y + weight w z = _
    rw [hw,add_zero]
  change (if weight w x = 0 then c σ * (A y * B z) else 0) =
    c σ * ((if weight w y = 0 then A y else 0) * B z)
  rw [he]
  split <;> simp

theorem survives {w : I → ℤ} {c : Perm (U ⊕ V) → K} {B : Tensor K I V}
    (hb : Supported w ⊥ B) (hl : Set.InjOn (cup c B) {A | Skew A})
    {A : Tensor K I U} (h : Skew A) (hn : ¬ Supported w ⊥ A) :
    ¬ Supported w ⊥ (cup c B A) := by
  intro he
  apply hn
  rw [← project_eq]
  apply hl (project_skew w h) h
  rw [← project_cup c hb A]
  exact project_eq.mpr he

theorem Labels.polarized {d : ℕ} [Fintype I] (L : Labels I d)
    {P D : I → I → K} (hp : Neutral L.total P) (hd : Neutral L.total D)
    (hdim : 0 < d) {b : ℕ}
    {c : Perm (U ⊕ V) → K} {B : Tensor K I V}
    (hb : Supported L.total ⊥ B) (hl : Set.InjOn (cup c B) {A | Skew A})
    {A : Tensor K I U} (h : Skew A)
    {x : U → I} (hx : A x ≠ 0) (hn : weight L.total x ≠ 0)
    (hg : Generated (L.tested K b) P D (cup c B A)) :
    (d:ℤ) + |∑ j, L.sig j| ≤ b := by
  have hs := survives hb hl h (fun H => hn (H _ hx))
  unfold Supported at hs
  push Not at hs
  obtain ⟨y,hy,hw⟩ := hs
  exact L.unbalanced hp hd hdim hg hy hw

end Nilsson.FourSharp

#print axioms Nilsson.FourSharp.project_cup
#print axioms Nilsson.FourSharp.survives
#print axioms Nilsson.FourSharp.Labels.polarized
