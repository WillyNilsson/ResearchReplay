import Scale.Lower
import Scale.Last
import Mathlib.Algebra.BigOperators.Fin

/-! Exact values and monotonicity. -/
namespace Scale
variable {k L D q q' : ℕ}

theorem Colored.more (h : Colored k L q D) (hq : q ≤ q') : Colored k L q' D := by
  obtain ⟨f,hf⟩ := h
  let e := Fin.castLEEmb hq
  refine ⟨fun x ↦ e (f x),?_⟩
  intro x y hc
  apply hf
  induction hc with
  | refl => exact .refl
  | @tail a b _ hu ih => exact .tail ih ⟨e.injective hu.1,hu.2⟩

def pad (x : Point k) : Point (k+1) := Fin.cons 0 x

@[simp] theorem rho_pad (x y : Point k) : rho (pad x) (pad y) = rho x y := by
  unfold rho
  rw [Fin.sum_univ_succ]
  simp [pad]

theorem Colored.down (h : Colored (k+1) L q D) : Colored k L q D := by
  obtain ⟨f,hf⟩ := h
  refine ⟨fun x ↦ f (pad x),?_⟩
  intro x y hc
  have he : Chain L f (pad x) (pad y) := Relation.ReflTransGen.lift pad
    (fun u v huv ↦ ⟨huv.1, by rw [rho_pad]; exact huv.2⟩) hc
  simpa using hf _ _ he

theorem Colored.subspace {n : ℕ} (h : Colored k L q D) (hn : n ≤ k) :
    Colored n L q D := by
  induction k, hn using Nat.le_induction with
  | base => exact h
  | succ k _ ih => exact ih h.down

/-- Uniformly bounded monochromatic L-components first become possible
    with exactly q colors. -/
def Exact (k L q : ℕ) :=
  Colored k L q (diameter k L) ∧ ∀ q' D, Colored k L q' D → q ≤ q'

theorem exact_at (hL : 0 < L) (small : 2*k*tail k L < 2^k) : Exact k L (k+1) := by
  refine ⟨(basic_bound k hL).colored,?_⟩
  intro q D hc
  by_contra! h
  exact lower_bound small D (hc.more (by omega))

theorem exact_four : Exact 4 2 4 := by
  refine ⟨(save_one (L:=2) (k:=4) (by decide) (by decide)).colored,?_⟩
  intro q D hc
  by_contra! h
  exact lower_bound (k:=3) (L:=2) (by decide) D (hc.down.more (by omega))

theorem first_values :
    Exact 1 2 2 ∧ Exact 2 2 3 ∧ Exact 3 2 4 ∧ Exact 4 2 4 := by
  exact ⟨exact_at (by decide) (by decide),exact_at (by decide) (by decide),
    exact_at (by decide) (by decide),exact_four⟩

end Scale
