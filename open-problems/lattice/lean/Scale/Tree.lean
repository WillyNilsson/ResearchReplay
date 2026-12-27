import Scale.Basic

/-! Complete binary trees of a given height, and three-mode tests. -/
namespace Scale

inductive Mode where
  | read
  | sum
  | skip
  deriving DecidableEq

open Mode
abbrev Test := ℕ → Mode

def modeAt (d i : ℕ) : Mode :=
  if i < d then read else if i = d then sum else skip

def Fits (s : Finset ℕ) (d : ℕ) (t : Test) :=
  ∀ i ∈ s, t i = modeAt d i

def after (t : Test) : Test := fun i ↦ t (i+1)

def liftSet (s : Finset ℕ) := s.image (·+1)

@[simp] theorem mode_self (d : ℕ) : modeAt d d = sum := by simp [modeAt]
@[simp] theorem mode_succ (d i : ℕ) : modeAt (d+1) (i+1) = modeAt d i := by
  simp [modeAt]

theorem lift_card (s : Finset ℕ) : (liftSet s).card ≤ s.card := Finset.card_image_le
theorem lift_mem {s : Finset ℕ} {a : ℕ} (h : a ∈ s) : a+1 ∈ liftSet s :=
  Finset.mem_image_of_mem _ h

theorem lift_bound {s : Finset ℕ} {h : ℕ} (hs : ∀ i ∈ s, i < h) :
    ∀ j ∈ liftSet s, j < h+1 := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
  exact Nat.succ_lt_succ (hs i hi)

theorem fits_after {s : Finset ℕ} {d : ℕ} {t : Test}
    (h : Fits (liftSet s) (d+1) t) : Fits s d (after t) := by
  intro i hi
  simpa only [after, mode_succ] using h _ (lift_mem hi)

inductive Tree : ℕ → Type where
  | leaf : Tree 0
  | node {h : ℕ} : Bool → Tree h → Tree h → Tree (h+1)
  deriving DecidableEq

namespace Tree
variable {h : ℕ}

/-- The output is the offset of a leaf from the left edge. -/
def out : {h : ℕ} → Tree h → ℕ
  | _, leaf => 0
  | n+1, node b l r => if b then 2^n + out r else out l

def cost : {h : ℕ} → Tree h → Tree h → ℕ
  | _, leaf, leaf => 0
  | _, node a l r, node b l' r' =>
      cost l l' + cost r r' + (if a = b then 0 else 1)

def eval : {h : ℕ} → Test → Tree h → Bool
  | _, _, leaf => false
  | _, t, node b l r =>
    let x := eval (after t) l
    let y := eval (after t) r
    match t 0 with
    | Mode.read => if b then y else x
    | sum => b ^^ (x ^^ y)
    | skip => x ^^ y

theorem cost_zero (a b : Tree h) : cost a b = 0 ↔ a=b := by
  induction a with
  | leaf => cases b; simp [cost]
  | node x l r hl hr =>
    cases b with
    | node y l' r' =>
      by_cases e : x=y <;> simp [cost,e,hl,hr]

theorem out_lt (a : Tree h) : out a < 2^h := by
  induction a with
  | leaf => simp [out]
  | node x l r hl hr =>
    simp only [out,pow_succ]
    split <;> omega

end Tree
end Scale
