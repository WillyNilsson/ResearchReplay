module

public import Nilsson.OrbitTrace
public import Nilsson.OrbitTransfer

/-! A trace pencil for every independent pair as in eq:ctbits yields
both the coefficient law and the orbit cover. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase
open Matrix Module Algebra IsLocalRing
open scoped Classical

variable {P X J : Type*} [Fintype P]
  {k : Type*} [Field k]
  {R K : P → Type*} [∀ p, CommRing (R p)] [∀ p, Field (K p)]
  [∀ p, Algebra (R p) (K p)] [∀ p, Algebra k (K p)]
  [∀ p, HenselianLocalRing (R p)]
  {V : X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module F (V x)]
  {O : J → Type*}
  (T : ∀ j, O j → TraceOrbit k R K) (source : ∀ j, O j → X)
  (B : ∀ x, (P → F) → Pairing (V x))

def Represents := ∀ (x : X) (v w : V x), LinearIndependent F ![v,w] →
  ∃ (j : J) (o : O j), source j o = x ∧
    ∀ u, B x u v w = B x 0 v w + ∑ p, u p * (T j o).value p

def response (x : X) (p : P) (v w : V x) :=
  B x (Pi.single p (1:F)) v w - B x 0 v w

theorem response_eq (x : X) (v w : V x) (t : P → F)
    (h : ∀ u, B x u v w = B x 0 v w + ∑ p, u p * t p) :
    ∀ p : P, response B x p v w = t p := by
  intro p
  rw [response,h (Pi.single p 1)]
  simp [Pi.single_apply,ite_mul]

variable (repr : Represents T source B)
include repr

theorem response_law (x : X) : BitLaw (B x) (response B x) := by
  intro u v w hi
  obtain ⟨j,o,_,h⟩ := repr x v w hi
  simp only [response_eq B x v w _ h]
  exact h u

variable [∀ p, IsIntegrallyClosed (R p)] [∀ p, IsFractionRing (R p) (K p)]
    (odd : ∀ p, (2 : ResidueField (R p)) ≠ 0)
    (base : ∀ j, O j) (fixed : ∀ j o, (T j o).gram = (T j (base j)).gram)

include fixed odd in
theorem trace_cover :
    Covers (fun j => (T j (base j)).gram) (fun j o => (T j o).second) source (response B) := by
  intro x v w hi
  obtain ⟨j,o,hx,h⟩ := repr x v w hi
  refine ⟨j,o,hx,fun p hp => ?_⟩
  change Bit.matrixTest ((T j (base j)).gram p) ((T j o).second p)
  rw [← fixed j o,(T j o).read odd,← response_eq B x v w _ h]
  exact hp

end Nilsson.ShaBase
end
