import Skew.Imports

/-!
The four colors on a 4-regular tree. Each color acts by an involution.
The function 2^{-distance} contracts by a factor at most 7/8 under their average.
-/

namespace Skew
noncomputable section

inductive Color
  | red | green | blue | white
  deriving DecidableEq

open Color

private def flip (c : Color) : List Color → List Color
  | [] => [c]
  | a :: w => if a = c then w else c :: a :: w

def Word := {w : List Color // w.IsChain (· ≠ ·)}

def root : Word := ⟨[], by simp⟩

private lemma valid (c : Color) {w : List Color} (h : w.IsChain (· ≠ ·)) :
    (flip c w).IsChain (· ≠ ·) := by
  cases w with
  | nil => simp [flip]
  | cons a w =>
    by_cases h' : a = c
    · simpa [flip, h'] using h.tail
    · simpa [flip, h'] using And.intro (Ne.symm h') h

def step (c : Color) (w : Word) : Word :=
  ⟨flip c w.val, valid c w.property⟩

lemma step_twice (c : Color) (w : Word) : step c (step c w) = w := by
  rcases w with ⟨_|⟨a,w⟩,h⟩
  · cases c <;> rfl
  · apply Subtype.ext
    change flip c (flip c (a :: w)) = a :: w
    by_cases h' : a = c
    · subst a
      cases w with
      | nil => simp [flip]
      | cons b w =>
        have hd := (List.isChain_cons_cons.mp h).1
        simp [flip, Ne.symm hd]
    · simp [flip, h']

def potential (w : Word) : ℝ := (1/2 : ℝ)^w.val.length

lemma potential_nonneg (w : Word) : 0 ≤ potential w := by
  unfold potential
  positivity

@[simp] lemma potential_root : potential root = 1 := by rfl

lemma potential_step (w : Word) :
    (potential (step red w) + potential (step green w) +
      potential (step blue w) + potential (step white w)) / 4 ≤
      (7/8 : ℝ) * potential w := by
  rcases w with ⟨_|⟨a,w⟩,h⟩
  · norm_num [potential, step, flip]
  · cases a <;> simp [potential, step, flip, pow_succ] <;> apply le_of_eq <;> ring

end
end Skew
