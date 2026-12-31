module

public import Nilsson.GoldPolar
import Mathlib.Tactic.Ring

/-!
# Assembling the ramified square from the two matches

The horizontal match fixes the two residues f and e_G H in (S4).
The vertical test fixes f and W of (S6). Their simultaneous match is
exactly lattice membership, and it yields the hypotheses used for (P2).
-/

@[expose] public section
noncomputable section

namespace Nilsson.Goldfeld
open Corner

variable {K : Type*} [Field K] [CharZero K] {O : Subring K} {u : K}
variable {G : Type*} {ρ : O →+* ZMod 2}

/-- The residue homomorphism has kernel 2O. The reverse implication is
automatic for any homomorphism into the binary field. -/
def Residue (ρ : O →+* ZMod 2) : Prop := ∀ x : O, ρ x = 0 → (x : K) / 2 ∈ O

theorem Residue.iff_eq (hρ : Residue ρ) (a b : O) :
    ρ a = ρ b ↔ ((a : K) - (b : K)) / 2 ∈ O := by
  refine ⟨fun h => ?_, red_eq ρ⟩
  exact hρ (a-b) (by rw [map_sub, h, sub_self])

/-- Two horizontally matched integral labels of type (S4). -/
structure Row (ρ : O →+* ZMod 2) (G : Type*) where
  a₀ : G → O
  a₁ : G → O
  b₀ : G → O
  b₁ : G → O
  H : ZMod 2
  same : ∀ i, ρ (a₁ i) = ρ (a₀ i)
  h₀ : ∀ i, ρ (b₀ i) = H
  h₁ : ∀ i, ρ (b₁ i) = H

namespace Row

def f (p : Row ρ G) (i : G) : ZMod 2 := ρ (p.a₀ i)
def χ [Fintype G] (p : Row ρ G) : ZMod 2 := ∑ i, p.f i

def carry (p : Row ρ G) (hρ : Residue ρ) (i : G) : O :=
  ⟨((p.a₁ i : K) - (p.a₀ i : K)) / 2, (hρ.iff_eq _ _).mp (p.same i)⟩

theorem twice_carry (p : Row ρ G) (hρ : Residue ρ) (i : G) :
    2 * p.carry hρ i = p.a₁ i - p.a₀ i := by
  apply Subtype.ext
  change 2 * (((p.a₁ i : K) - (p.a₀ i : K)) / 2) = (p.a₁ i : K) - (p.a₀ i : K)
  ring

def V (p : Row ρ G) (hρ : Residue ρ) (i : G) : ZMod 2 := ρ (p.carry hρ i)
def W (p : Row ρ G) (hρ : Residue ρ) (i : G) : ZMod 2 := p.V hρ i + p.H

/-- Two horizontal matches, stacked vertically. -/
def stack (p q : Row ρ G) (i : G) : Square K
  | c00 => ((p.a₀ i : K), (p.b₀ i : K))
  | c10 => ((p.a₁ i : K), (p.b₁ i : K))
  | c01 => ((q.a₀ i : K), (q.b₀ i : K))
  | c11 => ((q.a₁ i : K), (q.b₁ i : K))

theorem stack_mem_iff (hρ : Residue ρ) (p q : Row ρ G) :
    p.stack q ∈ regularLattice O G ↔ p.f = q.f ∧ p.W hρ = q.W hρ := by
  have shift (r : Row ρ G) (i : G) :
      ρ (r.carry hρ i + r.b₀ i) = r.W hρ i := by
    rw [map_add, r.h₀]
    rfl
  change (∀ i, S1 O (p.stack q i)) ↔ _
  constructor
  · intro hm
    constructor
    · funext i
      exact ((hρ.iff_eq (q.a₀ i) (p.a₀ i)).mpr (hm i).cross).symm
    · funext i
      rw [← shift, ← shift]
      exact ((hρ.iff_eq _ _).mpr (hm i).matchV).symm
  · rintro ⟨hf, hw⟩ i
    constructor
    · intro j
      cases j <;> simp only [stack] <;> exact ⟨Subtype.property _, Subtype.property _⟩
    · exact (p.carry hρ i).property
    · exact (q.carry hρ i).property
    · exact (hρ.iff_eq (q.a₀ i) (p.a₀ i)).mp (congrFun hf.symm i)
    · exact (hρ.iff_eq (p.b₁ i) (p.b₀ i)).mp ((p.h₁ i).trans (p.h₀ i).symm)
    · exact (hρ.iff_eq (q.b₁ i) (q.b₀ i)).mp ((q.h₁ i).trans (q.h₀ i).symm)
    · apply (hρ.iff_eq (q.carry hρ i + q.b₀ i) (p.carry hρ i + p.b₀ i)).mp
      rw [shift, shift, hw]

variable [Fintype G]

theorem stack_label (hρ : Residue ρ) (p q : Row ρ G)
    (hf : p.f = q.f) (hw : p.W hρ = q.W hρ) :
    Label ρ (p.stack q) p.χ (p.H + q.H) := by
  refine ⟨(p.stack_mem_iff hρ q).mpr ⟨hf, hw⟩, rfl, fun i => ?_⟩
  exact congrArg₂ (· + ·) (p.h₀ i) (q.h₀ i)

end Row


/-- The selected vertical pair. No lattice membership or pairing assumption. -/
structure Matched (hρ : Residue ρ) (G : Type*) where
  first : Row ρ G
  second : Row ρ G
  f : first.f = second.f
  W : first.W hρ = second.W hρ

variable [Fintype G] {hρ : Residue ρ}

def Matched.square (m : Matched hρ G) := m.first.stack m.second
def Matched.bits (m : Matched hρ G) : ZMod 2 × ZMod 2 :=
  (m.first.χ, m.first.H + m.second.H)

theorem Matched.label (m : Matched hρ G) : Label ρ m.square m.bits.1 m.bits.2 :=
  m.first.stack_label hρ m.second m.f m.W

/-- From four vertical matches with independent label differences to the
split-test input. Both integral columns are constructed. The second lies in
the true Weil-dual lattice for the entire old regular fiber. -/
theorem four_corner_test (hu : Ramified O u) (m : Fin 4 → Matched hρ G)
    (h₁ : (m 0).bits + (m 1).bits ≠ 0) (h₂ : (m 2).bits + (m 3).bits ≠ 0)
    (hne : (m 0).bits + (m 1).bits ≠ (m 2).bits + (m 3).bits) :
    let x := fun i => (m i).square
    (∀ i, x i ∈ regularLattice O G ∧
      ∀ y ∈ regularLattice O G, sumWeil y (regularC u (x i)) ∈ O) ∧
    ∃ z : O, (z : K) = sumWeil (x 0 + x 1) (regularC u (x 2 + x 3)) +
      sumWeil (regularC u (x 0 + x 1)) (x 2 + x 3) ∧ ρ z = 1 := by
  intro x
  refine ⟨fun i => ?_, P2 hu (m 0).label (m 1).label (m 2).label (m 3).label h₁ h₂ hne⟩
  have hx : x i ∈ regularLattice O G := (m i).label.mem
  refine ⟨hx, ?_⟩
  have he : regularC u (x i) ∈ regularC u '' (regularLattice O G : Set (G → Square K)) :=
    ⟨_, hx, rfl⟩
  rw [regular_image_eq_dual hu] at he
  exact he

end Nilsson.Goldfeld
end

