module

public import Nilsson.ShaKummerFactor

/-! Conditional field-valued version of eq:ctbits, per independent
pair. The scalar and local input hypotheses are exposed. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase
open IntermediateField Module
open scoped Classical

variable {E k L P C : Type*} [AddCommGroup E] [Module F E] [Fintype E]
  [Field k] [Field L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L]
  {M : Plane E} [Fintype P] [AddCommGroup C]

theorem quartic_ctbits (A : Action Gal(L/k) M) (x y : Gal(L/k) → E)
    (γ : Gal(L/k) → F) (hx : A.Cocycle x) (hy : A.Cocycle y) (hγ : A.Gamma x y γ)
    (fixed : ∀ z, (∀ g, A.ρ g z = z) → z = 0)
    (hi : LinearIndependent F ![A.cls x hx,A.cls y hy]) (hn : (-1 : L) ≠ 1)
    (a : E) (ι : F →+ C) (faithful : Function.Injective ι)
    (values : (P → F) → F)
    (K Ω : P → Type*) [∀ p, Field (K p)] [∀ p, Field (Ω p)]
    [∀ p, Algebra k (K p)] [∀ p, Algebra k (Ω p)]
    (i : ∀ p, L →ₐ[k] Ω p) (j : ∀ p, K p →ₐ[k] Ω p)
    (selected : P → Local P ι)
    (S : ∀ p, (selected p).Site A x y γ p (i p).toRingHom (j p).toRingHom)
    {T : Type} [Fintype T] (extra : T → Local P ι)
    (ordinary : ∀ t, (extra t).Ordinary)
    (original : ι (values 0) = (∑ p, (selected p).inv (selected p).original) +
      ∑ t, (extra t).inv (extra t).original)
    (twisted : ∀ v, ι (values v) = (∑ p, (selected p).inv ((selected p).twisted v)) +
      ∑ t, (extra t).inv ((extra t).twisted v)) :
    let B := fixedField (A.stab x hx a)
    finrank k B = 4 ∧
      ∃ (α : B) (f : ∀ p, B →ₐ[k] K p),
        α ≠ 0 ∧ IsSquare (Algebra.norm k α) ∧
        (∀ c : k, ∀ z : B, α ≠ algebraMap k B c * z ^ 2) ∧
        (∀ p, ∀ f' : B →ₐ[k] K p, f' = f p) ∧
        ∀ v, values v = values 0 + ∑ p, v p * squareBit (f p α) := by
  obtain ⟨u,ne,hu,h⟩ := A.quartic_kummer x y γ hx hy hγ fixed hi hn
  obtain ⟨hf,α,hα,hz,hnorm,hsc,_⟩ := h a
  have ht := A.transitive x hx fixed (show A.cls x hx ≠ 0 from hi.ne_zero 0) a
  choose f hf' using (fun p => (S p).factor_test hx a ht hu ne α hα)
  let Q : Places ι values (fun p => squareBit (f p α)) := {
    T := T
    selected := selected
    extra := extra
    at_selected := fun p => (hf' p).2.1
    at_extra := ordinary
    original := original
    twisted := twisted }
  exact ⟨hf,α,f,hz,hnorm,hsc,fun p => (hf' p).1,Q.change faithful⟩

end Nilsson.ShaBase
end
