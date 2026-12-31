module

public import Nilsson.Box
public import Nilsson.Corners

/-! Conditional finite form of the small-rank pair estimate in lem:ramsey. -/
@[expose] public section
noncomputable section
namespace Nilsson.Obstruction
open Matrix
variable {I : Type*} [LinearOrder I] [Fintype I]

def before (a b : Idx I) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

def pattern (a b c : Idx I) :=
  (before a b, before b a, before a c, before c a, before b c, before c b)

def Homogeneous (T : Big I →ₗ[F] Big I →ₗ[F] Big I) : Prop :=
  ∀ i a c j b d i' a' c' j' b' d' : Idx I,
    pattern i a c = pattern i' a' c' →
    pattern j b d = pattern j' b' d' →
    T (single a b 1) (single c d 1) i j = T (single a' b' 1) (single c' d' 1) i' j'

omit [Fintype I] in
theorem stable_of_homogeneous {T : Big I →ₗ[F] Big I →ₗ[F] Big I}
    (h : Homogeneous T) : Stable T where
  row l r hn a b c d i j := h _ _ _ _ _ _ _ _ _ _ _ _
    (by simp [pattern, before, hn, Ne.symm hn]) rfl
  col l s hn a b c d i j := h _ _ _ _ _ _ _ _ _ _ _ _
    rfl (by simp [pattern, before, hn, Ne.symm hn])
  input l m hm i hi a b c d j := h _ _ _ _ _ _ _ _ _ _ _ _
    (by simp [pattern, before, hm, hi, Ne.symm hm, Ne.symm hi]) rfl

variable {E V J : Type*} [AddCommGroup E] [Module F E] [Fintype E]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype J]

def point {L : ℕ} (x : E) (X : Fin L → E) (a : Fin L → F) := x + ∑ i, a i • X i

/-- After fixing other vectors and the coefficients, each independent box
must have a homogeneous cross-block realization. -/
def Extract (I : Type*) [LinearOrder I] [Fintype I] (u : J → E) (L : ℕ)
    (S : E → E → Form F V) (K : E → E → Submodule F V) : Prop :=
  ∀ (x y : E) (X Y : Fin L → E),
    LinearIndependent F (Sum.elim u (Fin.cons x (Fin.cons y (Fin.append X Y)))) →
    ∃ (a b : Long I → Fin L → F) (T : Big I →ₗ[F] Big I →ₗ[F] Big I),
      (∀ A B, T A B = T B A) ∧ (∀ A, T A A = A) ∧ Homogeneous T ∧
      Nonempty (Grid T
        (fun v w => S (point x X (a v)) (point y Y (b w)))
        (fun v w => K (point x X (a v)) (point y Y (b w))))

theorem density_bound (u : J → E) (hu : LinearIndependent F u) (L : ℕ)
    (S : E → E → Form F V) (K : E → E → Submodule F V)
    (extractable : Extract I u L S K) (r : ℕ) (hr : 4*r < Fintype.card I)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hsize : (2:ℝ)^(Fintype.card J + (2*L+2)) / Fintype.card E < δ ^ (2^(2*L))) :
    Box.density (fun p : E × E => rk (cut (S p.1 p.2) (K p.1 p.2)) ≤ r) < δ := by
  by_contra! h
  obtain ⟨x,y,X,Y,hi,hall⟩ := Box.independent_box u hu _ L δ hδ h hsize
  obtain ⟨a,b,T,hs,hd,ht,⟨G⟩⟩ := extractable x y X Y hi
  obtain ⟨v,w,hvw⟩ := high_corner G hs hd (stable_of_homogeneous ht) r hr
  exact hvw.not_ge (hall (a v) (b w))

end Nilsson.Obstruction
