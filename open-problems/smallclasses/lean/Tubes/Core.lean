import Std
/-! Six-cycles and the integral edge test. No numerical approximation. -/
namespace Tubes

abbrev Color := Fin 4

structure Ring (V : Type) where
  a : V
  b : V
  c : V
  d : V
  e : V
  f : V
  deriving DecidableEq

abbrev Row := Ring Color

variable {V : Type}

def Ring.map (r : Ring V) (c : V → Color) : Row :=
  ⟨c r.a, c r.b, c r.c, c r.d, c r.e, c r.f⟩

def proper (r : Row) : Bool :=
  r.a != r.b && r.b != r.c && r.c != r.d &&
  r.d != r.e && r.e != r.f && r.f != r.a

def triple (r : Row) : Bool :=
  r.a == r.d && r.b == r.e && r.c == r.f

def walk (r : Ring V) (F : V → V → Int) : Int :=
  F r.a r.b + F r.b r.c + F r.c r.d +
  F r.d r.e + F r.e r.f + F r.f r.a

def test (i j a b : Color) : Int :=
  let sign := if a < b then (1 : Int) else if a = b then 0 else -1
  if (a == i && b == j) || (a == j && b == i) then -sign else sign

def tests (r : Row) : Bool :=
  walk r (test 0 0) % 4 == 2 &&
  walk r (test 0 1) % 4 == 2 && walk r (test 0 2) % 4 == 2 &&
  walk r (test 0 3) % 4 == 2 && walk r (test 1 2) % 4 == 2 &&
  walk r (test 1 3) % 4 == 2 && walk r (test 2 3) % 4 == 2

set_option maxHeartbeats 3000000 in
private theorem sound :
    ∀ a b c d e f : Color, let r : Row := ⟨a,b,c,d,e,f⟩
      (proper r && tests r && !triple r) = false := by
  decide +kernel

theorem repeated (r : Row) (h : proper r)
    (ht : ∀ i j, walk r (test i j) % 4 = 2) : triple r := by
  have good : tests r = true := by simp [tests, ht]
  have z := sound r.a r.b r.c r.d r.e r.f
  change (proper r && tests r && !triple r) = false at z
  simpa [h, good] using z

theorem test_flip : ∀ i j a b : Color, test i j a b = -test i j b a := by
  decide +kernel

theorem test_odd : ∀ i j a b : Color, a ≠ b → test i j a b % 2 = 1 := by
  decide +kernel

def square (a b c d t : Color) : Prop :=
  a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ a ∧
  a ≠ t ∧ b ≠ t ∧ c ≠ t ∧ d ≠ t

theorem backtrack : ∀ a b c d t, square a b c d t → a = c ∨ b = d := by
  unfold square
  decide +kernel

theorem cancel {a b c d t} (h : square a b c d t) (i j : Color) :
    test i j a b + test i j b c + test i j c d + test i j d a = 0 := by
  rcases backtrack a b c d t h with h | h
  · subst c
    rw [test_flip i j b a, test_flip i j d a]
    omega
  · subst d
    rw [test_flip i j b a, test_flip i j c b]
    omega

end Tubes
