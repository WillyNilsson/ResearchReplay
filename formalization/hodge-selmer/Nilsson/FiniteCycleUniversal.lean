module

public import Nilsson.FiniteCycleComparison

/-!
# Universal strict-comparison criterion over a class closed under sections

The type X may carry the algebraically closed ground field along with
the embedded variety. Thus induction on dimension is simultaneous over
all fields and all embeddings.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle

structure Family (X : Type*) where
  dim : X → ℕ
  Y : X → ℕ → X
  B : X → Prop
  u : X → ℕ
  v : X → ℕ → ℕ
  s : X → ℕ
  R : X → ℕ → ℕ → ℕ
  base : ∀ x, dim x < 2 → B x
  lower : ∀ x, 2 ≤ dim x → ∀ d, 3 ≤ d → dim (Y x d) < dim x
  abundant : ∀ x, 2 ≤ dim x → ∀ m : ℕ, ∃ d, 3 ≤ d ∧ m < v x d

namespace Family

variable {X : Type*} (F : Family X)

def divisor (x : X) := if (F.dim x-1) % 2 = 0 then 1 else 2

def index (x : X) (d : ℕ) := F.v x d / F.divisor x + 1

def Large (x : X) (d : ℕ) := 3 ≤ d ∧ max 8 (F.u x+2) < F.v x d

def Admissible (x : X) (d : ℕ) := F.Large x d ∧ F.B (F.Y x d)

/-- The comparison hypothesis in (strict) contains no assumption
about B on either hypersurface. -/
def Strict : Prop := ∀ x, 2 ≤ F.dim x → ∃ d e, F.Large x d ∧ 3 ≤ e ∧ F.v x d < F.v x e ∧
  F.R x e (F.index x d) > F.R x d (F.index x d)

theorem induction (step : ∀ x, 2 ≤ F.dim x → (∀ d, 3 ≤ d → F.B (F.Y x d)) → F.B x) :
    ∀ x, F.B x := by
  suffices ∀ n : ℕ, ∀ x, F.dim x = n → F.B x from fun x => this _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx
    by_cases h : 2 ≤ F.dim x
    · exact step x h (fun d hd => ih _ ((F.lower x h d hd).trans_eq hx) _ rfl)
    exact F.base x (by omega)

variable (K : Type*) [Field K] [CharZero K]

/-- Geometric data are required only for admissible degrees. The
complementary dimensions p depend on x, and are uniform in d. -/
def Models : Prop :=
  ∀ x, 2 ≤ F.dim x → ∃ p, p 0 = 1 ∧ ∀ d, F.Admissible x d →
    (F.B x ↔ F.s x = 0) ∧ Section K p (F.v x d) (F.s x) (F.R x d) (F.divisor x)

theorem compare (M : F.Models K) (x : X) (hx : 2 ≤ F.dim x) (d e : ℕ)
    (hd : F.Admissible x d) (he : F.Admissible x e) (hw : F.v x d < F.v x e) :
    F.R x e (F.index x d) > F.R x d (F.index x d) ↔ F.B x := by
  obtain ⟨p,hp,H⟩ := M x hx
  exact (finite hp hw (H d hd).1 (H d hd).2 (H e he).2).test.1

theorem universal (M : F.Models K) : (∀ x, F.B x) ↔ F.Strict := by
  constructor
  · intro h x hx
    obtain ⟨d,hd,hv⟩ := F.abundant x hx (max 8 (F.u x+2))
    obtain ⟨e,he,hw⟩ := F.abundant x hx (F.v x d)
    exact ⟨d,e,⟨hd,hv⟩,he,hw,(F.compare K M x hx d e ⟨⟨hd,hv⟩,h _⟩
      ⟨⟨he,hv.trans hw⟩,h _⟩ hw).mpr (h x)⟩
  intro h
  apply F.induction
  intro x hx hy
  obtain ⟨d,e,hd,he,hw,ht⟩ := h x hx
  exact (F.compare K M x hx d e ⟨hd,hy _ hd.1⟩ ⟨⟨he,hd.2.trans hw⟩,hy _ he⟩ hw).mp ht

end Family
end Nilsson.FiniteCycle

#print axioms Nilsson.FiniteCycle.Family.universal
