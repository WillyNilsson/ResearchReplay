module

public import Nilsson.OrbitLaw

/-! The final conditional implication for thm:shabase with the same
trace orbits in the bit law and height estimate. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase
open Matrix Module Algebra IsLocalRing
open scoped Classical

variable {P X Y J : Type*} [Fintype P]
  {k : Type*} [Field k]
  {R K : P → Type*} [∀ p, CommRing (R p)] [∀ p, Field (K p)]
  [∀ p, Algebra (R p) (K p)] [∀ p, Algebra k (K p)]
  [∀ p, HenselianLocalRing (R p)] [∀ p, IsIntegrallyClosed (R p)]
  [∀ p, IsFractionRing (R p) (K p)] [∀ p, Finite (ResidueField (R p))]
  {V : X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module F (V x)]
  [Fintype J] {O : J → Type*} [∀ j, Finite (O j)] [Finite X] [∀ x, Finite (V x)]
  [Finite Y]

theorem trace_proportion
    (odd : ∀ p, (2 : ResidueField (R p)) ≠ 0) (three : ∀ p, (3 : ResidueField (R p)) ≠ 0)
    (T : ∀ j, O j → TraceOrbit k R K) (source : ∀ j, O j → X)
    (base : ∀ j, O j) (fixed : ∀ j o, (T j o).gram = (T j (base j)).gram)
    (B : ∀ x, (P → F) → Pairing (V x)) (repr : Represents T source B)
    (alt : ∀ x u, Alt (B x u))
    (data : ∀ x u, Minimal (B x u) → Data (B x u))
    (f : X → (P → F) → Y) (inj : ∀ u, Function.Injective fun x => f x u)
    (Q : Y → Prop) (transfer : ∀ x u h, (data x u h).Outcome → Q (f x u))
    (H L C δ c : ℚ) (hH : 0 ≤ H) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (leading : (Fintype.card J : ℚ) ≤ L*H)
    (orbit : ∀ j,
      (Nat.card {o : O j // ∀ p, Bit.matrixTest ((T j (base j)).gram p) ((T j o).second p)} : ℚ)
        ≤ H^4 * (C * Bit.matrixMass (T j (base j)).gram + δ))
    (lower : c * H^5 * Bit.shortMass (fun p => ResidueField (R p)) ≤ (Nat.card X : ℚ))
    (many : L*C*(1/2)^Fintype.card P ≤ c/4)
    (tail : L*δ ≤ c/4 * Bit.shortMass (fun p => ResidueField (R p))) :
    c/6 * H^5 * Bit.shortMass (fun p => ResidueField (R p)) ≤ (Nat.card {y // Q y} : ℚ) := by
  have prop (j : J) := (T j (base j)).gram_properties odd
  exact orbit_proportion (ι := fun _ => Fin 4) odd three (fun _ => Fintype.card_fin 4)
    (fun j => (T j (base j)).gram) (fun j o => (T j o).second)
    (fun j p => (prop j p).1) (fun j p => (prop j p).2.1) (fun j p => (prop j p).2.2)
    H L C δ c hH hC hδ leading orbit lower source (response B)
    (trace_cover T source B repr odd base fixed) B (response_law T source B repr)
    alt data f inj Q transfer many tail

end Nilsson.ShaBase
end
