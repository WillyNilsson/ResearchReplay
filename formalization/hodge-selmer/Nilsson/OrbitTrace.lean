module

public import Nilsson.BitBridge

/-! A trace pencil and its compatible lattices at all selected places.
The basis dimension is transported to the common index set Fin 4. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase
open Matrix Module Algebra IsLocalRing
open scoped Classical

variable {P : Type*}

structure TraceOrbit (k : Type*) [Field k]
    (R K : P → Type*) [∀ p, CommRing (R p)] [∀ p, Field (K p)]
    [∀ p, Algebra (R p) (K p)] [∀ p, Algebra k (K p)]
    [∀ p, HenselianLocalRing (R p)] where
  (B : Type)
  [fieldB : Field B]
  [alg : Algebra k B]
  [fd : FiniteDimensional k B]
  [sep : Algebra.IsSeparable k B]
  four : finrank k B = 4
  basis : PowerBasis k B
  α : B
  sq : IsSquare (norm k α)
  f : ∀ p, B →ₐ[k] K p
  unique : ∀ p, ∀ f' : B →ₐ[k] K p, f' = f p
  model : ∀ p, Pencil.Model basis α (R p) (K p)
  good : ∀ p, ((model p).T.map (residue (R p))).charpoly.Separable

namespace TraceOrbit

attribute [instance] fieldB alg fd sep

def move {n : ℕ} {κ : Type*} (e : n = 4) (A : Matrix (Fin n) (Fin n) κ) :
    Matrix (Fin 4) (Fin 4) κ := e ▸ A

theorem move_gram {n : ℕ} {κ : Type*} [Field κ] (e : n = 4)
    (A : Matrix (Fin n) (Fin n) κ) (hs : A.IsSymm) (hn : A.det ≠ 0) (hq : IsSquare A.det) :
    (move e A).IsSymm ∧ (move e A).det ≠ 0 ∧ IsSquare (move e A).det := by
  subst n
  exact ⟨hs,hn,hq⟩

theorem move_test {n : ℕ} {κ : Type*} [Field κ] (e : n = 4)
    (A D : Matrix (Fin n) (Fin n) κ) :
    Bit.matrixTest (move e A) (move e D) ↔ Bit.matrixTest A D := by
  subst n
  rfl

variable {k : Type*} [Field k]
    {R K : P → Type*} [∀ p, CommRing (R p)] [∀ p, Field (K p)]
    [∀ p, Algebra (R p) (K p)] [∀ p, Algebra k (K p)]
    [∀ p, HenselianLocalRing (R p)] (T : TraceOrbit k R K)

theorem dim : T.basis.dim = 4 := T.basis.finrank.symm.trans T.four

def gram (p : P) := move T.dim ((T.model p).G.map (residue (R p)))

def second (p : P) := move T.dim ((T.model p).H.map (residue (R p)))

def value (p : P) := squareBit (T.f p T.α)

variable [∀ p, IsIntegrallyClosed (R p)] [∀ p, IsFractionRing (R p) (K p)]
    (odd : ∀ p, (2 : ResidueField (R p)) ≠ 0)

include odd

theorem gram_properties (p : P) :
    (T.gram p).IsSymm ∧ (T.gram p).det ≠ 0 ∧ IsSquare (T.gram p).det :=
  move_gram T.dim _ ((T.model p).G_symmetric.map _) (T.model p).G_unit.ne_zero
    ((T.model p).G_square (odd p) T.four T.sq)

theorem read (p : P) :
    Bit.matrixTest (T.gram p) (T.second p) ↔ T.value p = 0 := by
  rw [gram,second,move_test]
  exact (T.model p).test_iff (odd p) T.four (T.good p) (T.f p) (T.unique p)

end TraceOrbit
end Nilsson.ShaBase
end
