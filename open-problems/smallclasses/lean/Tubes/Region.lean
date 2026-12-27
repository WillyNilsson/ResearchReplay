import Tubes.Core
/-! An arbitrary punctured base with a signed face-chain identity.
    Face occurrences may be repeated or reversed to encode integer coefficients. -/
namespace Tubes

structure Quad (V : Type) where
  a : V
  b : V
  c : V
  d : V

structure Base (V : Type) where
  rim : Ring V
  cells : List (Quad V)
  chain : List (V × V)

variable {V : Type}

def edgeSum (F : V → V → Int) (P : List (V × V)) :=
  (P.map fun e => F e.1 e.2).sum

def cellSum (F : V → V → Int) (P : List (Quad V)) :=
  (P.map fun q => F q.a q.b + F q.b q.c + F q.c q.d + F q.d q.a).sum

def Certified (B : Base V) : Prop :=
  B.chain.length % 2 = 1 ∧
  ∀ F : V → V → Int, (∀ a b, F a b = -F b a) →
    walk B.rim F = 2 * edgeSum F B.chain + cellSum F B.cells

def Colored (B : Base V) (col : V → Color) : Prop :=
  proper (B.rim.map col) ∧
  (∀ e ∈ B.chain, col e.1 ≠ col e.2) ∧
  ∀ q ∈ B.cells, ∃ t, square (col q.a) (col q.b) (col q.c) (col q.d) t

theorem edge_mod (P : List (V × V)) (col : V → Color)
    (h : ∀ e ∈ P, col e.1 ≠ col e.2) (i j : Color) :
    edgeSum (fun a b => test i j (col a) (col b)) P % 2 = (P.length : Int) % 2 := by
  induction P with
  | nil => simp [edgeSum]
  | cons e R ih =>
    have h₁ := test_odd i j _ _ (h e (by simp))
    have h₂ := ih (fun x hx => h x (by simp [hx]))
    simp only [edgeSum, List.map_cons, List.sum_cons, List.length_cons] at h₂ ⊢
    omega

theorem cell_zero (P : List (Quad V)) (col : V → Color)
    (h : ∀ q ∈ P, ∃ t, square (col q.a) (col q.b) (col q.c) (col q.d) t)
    (i j : Color) : cellSum (fun a b => test i j (col a) (col b)) P = 0 := by
  induction P with
  | nil => simp [cellSum]
  | cons q R ih =>
    obtain ⟨_, hq⟩ := h q (by simp)
    have h₁ := cancel hq i j
    have h₂ := ih (fun x hx => h x (by simp [hx]))
    simp only [cellSum, List.map_cons, List.sum_cons] at h₂ ⊢
    omega

theorem forced_rim (B : Base V) (h : Certified B) (col : V → Color)
    (hk : Colored B col) : triple (B.rim.map col) := by
  apply repeated _ hk.1
  intro i j
  let F := fun a b => test i j (col a) (col b)
  have he : walk (B.rim.map col) (test i j) =
      2 * edgeSum F B.chain + cellSum F B.cells :=
    h.2 F (fun a b => test_flip i j (col a) (col b))
  have hz : cellSum F B.cells = 0 := cell_zero B.cells col hk.2.2 i j
  have hp : edgeSum F B.chain % 2 = (B.chain.length : Int) % 2 :=
    edge_mod B.chain col hk.2.1 i j
  have hl := h.1
  omega

end Tubes
