import Cube.Imports

/-! Dyadic averaging on the integer lattice. The one-step identities
are exact at both first and second differences. -/

namespace Cube.Rounding

noncomputable section

abbrev Grid (ι : Type*) := ι → ℤ

variable {ι : Type*}

def half (x : Grid ι) : Grid ι := fun i => x i / 2

theorem half_dup (x a : Grid ι) : half (x + a + a) = half x + a := by
  funext i
  simp only [half, Pi.add_apply]
  omega

def avg (a : Grid ι) (f : Grid ι → ℝ) (x : Grid ι) := (f x + f (x + a)) / 2

def roll (D : List (Grid ι)) (f : Grid ι → ℝ) := D.foldr avg f

def lower (D : List (Grid ι)) (f : Grid ι → ℝ) : Grid ι → ℝ := roll D (f ∘ half)

def jump (a : Grid ι) (f : Grid ι → ℝ) (x : Grid ι) := f (x + a) - f x

def walk (D : List (Grid ι)) : ℕ → (Grid ι → ℝ) → Grid ι → ℝ
  | 0, f => f
  | m + 1, f => fun x => 2 * lower D (walk D m f) x

variable {D T : List (Grid ι)} {f : Grid ι → ℝ} {a b x : Grid ι}

theorem roll_perm (hp : D.Perm T) (f : Grid ι → ℝ) : roll D f = roll T f := by
  letI : LeftCommutative (avg (ι := ι)) := by
    constructor
    intro x y g
    funext z
    unfold avg
    rw [add_right_comm z x y]
    ring
  exact hp.foldr_eq f

@[simp] theorem roll_nil (f : Grid ι → ℝ) : roll [] f = f := rfl
@[simp] theorem roll_cons (a : Grid ι) (D : List (Grid ι)) (f : Grid ι → ℝ) :
    roll (a :: D) f = avg a (roll D f) := rfl

theorem jump_roll (a : Grid ι) (D : List (Grid ι)) (f : Grid ι → ℝ) (x : Grid ι) :
    jump a (roll D f) x = roll D (jump a f) x := by
  induction D generalizing x with
  | nil => rfl
  | cons b D ih =>
    rw [roll_cons, roll_cons, avg, ← ih, ← ih]
    unfold jump avg
    rw [add_right_comm x a b]
    ring

theorem roll_bounds {lo hi : ℝ} (hb : ∀ s : List (Grid ι), s.Sublist D → f (x + s.sum) ∈ Set.Icc lo hi) :
    roll D f x ∈ Set.Icc lo hi := by
  induction D generalizing x with
  | nil => simpa using hb [] (.refl _)
  | cons a D ih =>
    have h₁ := ih (x := x) (fun s hs => hb s (hs.cons a))
    have h₂ := ih (x := x + a) (fun s hs => by
      simpa only [List.sum_cons, add_assoc] using hb (a :: s) (hs.cons₂ a))
    rcases h₁ with ⟨hl, hu⟩
    rcases h₂ with ⟨hl', hu'⟩
    rw [roll_cons, avg]
    exact ⟨by linarith, by linarith⟩

theorem lower_scale (D : List (Grid ι)) (c : ℝ) (f : Grid ι → ℝ) (x : Grid ι) :
    lower D (fun y => c * f y) x = c * lower D f x := by
  induction D generalizing x with
  | nil => rfl
  | cons a D ih =>
    change (lower D _ x + lower D _ (x+a))/2 = c * ((lower D f x + lower D f (x+a))/2)
    rw [ih, ih]
    ring

variable [DecidableEq (Grid ι)]

theorem jump_lower (ha : a ∈ D) (f : Grid ι → ℝ) (x : Grid ι) :
    jump a (lower D f) x = lower (D.erase a) (jump a f) x / 2 := by
  have he : jump (a + a) (f ∘ half) = jump a f ∘ half := by
    funext y
    simp [jump, ← add_assoc, half_dup]
  unfold lower
  rw [roll_perm (List.perm_cons_erase ha), roll_cons, ← he, ← jump_roll]
  unfold jump avg
  rw [← add_assoc]
  ring

theorem jump_walk_succ (ha : a ∈ D) (m : ℕ) (f : Grid ι → ℝ) (x : Grid ι) :
    jump a (walk D (m+1) f) x = lower (D.erase a) (jump a (walk D m f)) x := by
  have h := jump_lower ha (walk D m f) x
  rw [walk]
  unfold jump at *
  linarith

theorem jump_jump_walk_succ (ha : a ∈ D) (hb : b ∈ D.erase a)
    (m : ℕ) (f : Grid ι → ℝ) (x : Grid ι) :
    jump b (jump a (walk D (m+1) f)) x =
      lower ((D.erase a).erase b) (jump b (jump a (walk D m f))) x / 2 := by
  rw [show jump a (walk D (m+1) f) = _ from funext (jump_walk_succ ha m f)]
  exact jump_lower hb _ x

theorem jump_jump_bound (ha : a ∈ D) (hb : b ∈ D.erase a)
    {C : ℝ} (hf : ∀ x, |f x| ≤ C) (m : ℕ) (x : Grid ι) :
    |jump b (jump a (walk D m f)) x| ≤ (1/2 : ℝ) ^ m * (4*C) := by
  induction m generalizing x with
  | zero =>
    simp only [walk, jump, abs_le, pow_zero, one_mul]
    have h₁ := abs_le.mp (hf (x + b + a))
    have h₂ := abs_le.mp (hf (x + b))
    have h₃ := abs_le.mp (hf (x + a))
    have h₄ := abs_le.mp (hf x)
    constructor <;> linarith
  | succ m ih =>
    rw [jump_jump_walk_succ ha hb, lower, abs_le, pow_succ]
    have he := roll_bounds (D := (D.erase a).erase b)
      (f := jump b (jump a (walk D m f)) ∘ half) (x := x)
      (lo := -((1/2 : ℝ)^m * (4*C))) (hi := (1/2 : ℝ)^m * (4*C))
      (fun s _ => abs_le.mp (ih (half (x+s.sum))))
    rcases he with ⟨hl, hu⟩
    constructor <;> linarith

end
end Cube.Rounding
