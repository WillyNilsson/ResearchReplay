import Borel.WordUpperScale

/-!
# A uniform logarithmic upper bound for products in the matching and repair

The combinatorial input here is that each move is made up of two bounded
grid translations and one (possibly rescaled) product of at most M(k+1)
letters, or is an inverse of such a move. This file checks the resulting
common word bound. Existence of a partition with those moves is separate.
-/

open Function
noncomputable section
namespace WordUpper

variable {d n k M : ℕ} {f g : Space d → Space d}

private theorem neg_sign {a : ℝ} (ha : a = 1 ∨ a = -1) :
    -a = 1 ∨ -a = -1 := by
  rcases ha with rfl | rfl <;> simp

theorem Cost.inverse (hf : Cost d n f) : ∃ h, Cost d n h ∧ LeftInverse h f := by
  induction hf with
  | empty => exact ⟨_, .empty, fun _ => rfl⟩
  | unit i a ha =>
    refine ⟨_, .unit i (-a) (neg_sign ha), fun x => ?_⟩
    change (shift i (-a) ∘ shift i a) x = x
    rw [← shift_add, neg_add_cancel, shift_zero, id_eq]
  | rotation h s hs => exact ⟨_, .rotation h (-s) (neg_sign hs), cancel_turn h hs⟩
  | @comp n m f g _ _ ih ig =>
    obtain ⟨u, hu, he⟩ := ih
    obtain ⟨v, hv, he'⟩ := ig
    rw [Nat.add_comm]
    exact ⟨_, hv.comp hu, fun x => by simp only [comp_apply, he (g x), he' x]⟩
  | mono _ h ih =>
    obtain ⟨u, hu, he⟩ := ih
    exact ⟨_, hu.mono h, he⟩

theorem Cost.of_rightInverse (hf : Cost d n f) (h : RightInverse g f) : Cost d n g := by
  obtain ⟨u, hu, he⟩ := hf.inverse
  have eq : u = g := by
    funext x
    exact (congrArg u (h x)).symm.trans (he (g x))
  exact eq ▸ hu

def Grid (k : ℕ) (u : Space d) : Prop :=
  ‖u‖ ≤ d ∧ ∀ i, ∃ z : ℤ, u i = z / 5^k

/-- Here s = 0 covers the initial matching and s = k covers repair.
Zero translations are allowed. -/
inductive Move (d k M : ℕ) : (Space d → Space d) → Prop where
  | product {u v : Space d} {s : ℕ} {g : Space d → Space d}
      (hu : Grid k u) (hv : Grid k v) (hs : s ≤ k)
      (hg : Cost d (M*(k+1)) g) :
      Move d k M (fun x => ((5:ℝ)^s)⁻¹ • g ((5:ℝ)^s • (x + u)) + v)
  | inverse {f g : Space d → Space d} (hf : Move d k M f) (hg : RightInverse g f) :
      Move d k M g

private theorem grid_cost (hd : 2 ≤ d) {u : Space d} (hu : Grid k u) :
    Cost d (d*(d+28)*(k+1)) (fun x => x + u) := by
  obtain ⟨n, hn, hb⟩ := translation hd k u hu.2
  apply hn.mono
  have h : (n:ℝ) ≤ d * ((d:ℝ) + 28 * k) := hb.trans (by gcongr; exact hu.1)
  have h' : n ≤ d*(d+28*k) := by exact_mod_cast h
  exact h'.trans (by nlinarith [Nat.zero_le (d*d*k)])

def coeff (d M : ℕ) := 2*d*(d+28) + M + d*(29*M+28)

theorem Move.bound (hd : 2 ≤ d) (hf : Move d k M f) : Cost d (coeff d M * (k+1)) f := by
  induction hf with
  | @product u v s g hu hv hs hg =>
    obtain ⟨l, hl, hb⟩ := hg.rescale hd s
    have le : l ≤ M*(k+1) + d*(29*(M*(k+1)) + 28*s) := by exact_mod_cast hb
    have h := (grid_cost hd hv).comp (hl.comp (grid_cost hd hu))
    apply h.mono
    unfold coeff
    nlinarith [Nat.mul_le_mul_left d hs]
  | inverse _ hg ih => exact ih.of_rightInverse hg

/-- If r * 5^k ≤ t with t fixed, a single radius suffices for all moves in any
family meeting the product hypothesis, independently of its cardinality. -/
theorem family_upper {I : Type*} (u : I → Space d → Space d) {r t : ℝ}
    (hd : 2 ≤ d) (hr : 0 < r) (hk : r * (5:ℝ)^k ≤ t)
    (hu : ∀ i, Move d k M (u i)) :
    ∃ L : ℕ, (L:ℝ) ≤ coeff d M * (Real.log (t/r) / Real.log 5 + 1) ∧
      ∀ i, Cost d L (u i) := by
  have h : (5:ℝ)^k ≤ t/r := (le_div_iff₀ hr).mpr (by rwa [mul_comm])
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at hl
  have hkl := (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 5))).mpr hl
  refine ⟨_, ?_, fun i => (hu i).bound hd⟩
  push_cast
  gcongr

end WordUpper
#print axioms WordUpper.family_upper
