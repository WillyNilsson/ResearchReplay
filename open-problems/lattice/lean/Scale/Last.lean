import Scale.Search

/-! Coloring by the last descent, and the opposite-search argument. -/
namespace Scale
variable {k L : ℕ}

def lastOne (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => if b (n+1) then n+1 else lastOne b n

theorem last_le (b : ℕ → Bool) (k : ℕ) : lastOne b k ≤ k := by
  induction k with
  | zero => simp [lastOne]
  | succ k ih => rw [lastOne]; split <;> omega

theorem last_true (b : ℕ → Bool) (hb : b 0 = true) (k : ℕ) :
    b (lastOne b k) = true := by
  induction k with
  | zero => exact hb
  | succ k ih => rw [lastOne]; split <;> assumption

theorem last_gt {b : ℕ → Bool} (k i : ℕ)
    (hi : i ≤ k) (hg : lastOne b k < i) : b i = false := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [lastOne] at hg
    split at hg
    · omega
    rename_i hh
    by_cases h : i=k+1
    · subst i; simpa using hh
    exact ih (by omega) hg

theorem last_descent (b : ℕ → Bool) (hb : Admissible k b) :
    Descent b (lastOne b k) := by
  refine ⟨last_true b hb.1 _,?_⟩
  rcases Nat.lt_or_ge k (lastOne b k + 1) with h|h
  · exact hb.2 _ h
  exact last_gt k _ h (by omega)

theorem basic_bound (k : ℕ) (hL : 0 < L) :
    Periodic k L (k+1) (diameter k L) (period k L) := by
  let c (b : ℕ → Bool) : Fin (k+1) := ⟨lastOne b k,Nat.lt_succ_iff.mpr (last_le b k)⟩
  exact by_descent hL (by simp) c (fun b ↦ lastOne b k)
    (fun b hb ↦ last_descent b hb)
    (fun _ _ _ _ _ h ↦ congrArg Fin.val h)

def Tree.opp : {n : ℕ} → Tree n → ℕ
  | _, leaf => 0
  | n+1, node a l r => if a then opp l else 2^n + opp r

theorem Tree.opp_lt {n : ℕ} (a : Tree n) : a.opp < 2^n := by
  induction a with
  | leaf => simp [opp]
  | node x l r hl hr =>
    simp only [opp,pow_succ]
    split <;> omega

theorem Tree.opp_cost {n : ℕ} (a b : Tree n) (he : a.opp=b.out) :
    n ≤ a.cost b := by
  induction a with
  | leaf => exact Nat.zero_le _
  | @node h x l r hl hr =>
    cases b with
    | node y l' r' =>
      have a1 := l.opp_lt
      have a2 := l'.out_lt
      cases x <;> cases y <;> simp [opp,out] at he <;> simp [cost]
      · omega
      · have := hr r' he; omega
      · have := hl l' he; omega
      · omega

def Nearby (L : ℕ) (b c : ℕ → Bool) := ∀ s, difference s b c ≤ L

theorem Nearby.symm {b c : ℕ → Bool} (h : Nearby L b c) : Nearby L c b := by
  intro s
  simpa only [difference, ne_comm] using h s

theorem no_collision {b c : ℕ → Bool}
    (hb : b (2^L) = true) (hc : c (2^L) = false) (hn : Nearby L b c) :
    (tree b L 0).opp ≠ (tree c L 0).out := by
  intro eq
  have a := Tree.opp_cost _ _ eq
  rw [tree_cost, zero_add] at a
  have d := hn (Finset.Ioo 0 (2^L+1))
  have p := Nat.pow_pos (by decide : 0 < 2) (n:=L)
  rw [split_diff b c p (Nat.lt_succ_self _),if_neg (by rw [hb,hc]; decide)] at d
  omega

def newRank (k L : ℕ) (b : ℕ → Bool) :=
  if 2^L < lastOne b k then lastOne b k
  else if b (2^L) then 2^L else (tree b L 0).out

def newColor (k L : ℕ) (b : ℕ → Bool) :=
  if 2^L < lastOne b k then lastOne b k - 1
  else if b (2^L) then (tree b L 0).opp else (tree b L 0).out

theorem newRank_good (hk : 2^L ≤ k) (b : ℕ → Bool) (hb : Admissible k b) :
    Descent b (newRank k L b) := by
  unfold newRank
  split
  · exact last_descent b hb
  rename_i h
  split
  · rename_i h'
    have h₀ : 2^L = lastOne b k := by
      by_contra g
      have := last_gt k _ hk (show lastOne b k < 2^L by omega)
      simp [this] at h'
    rw [h₀]; exact last_descent b hb
  rename_i h'
  simpa using search_descent b L 0 hb.1 (by simpa using h')

theorem newColor_lt (hk : 2^L ≤ k) (b : ℕ → Bool) :
    newColor k L b < k := by
  have a := (tree b L 0).out_lt
  have c := (tree b L 0).opp_lt
  have d := last_le b k
  unfold newColor
  split
  · omega
  split <;> omega

theorem newColor_ok (b c : ℕ → Bool) (hn : Nearby L b c)
    (he : newColor k L b = newColor k L c) :
    newRank k L b = newRank k L c := by
  have a₁ := (tree b L 0).out_lt
  have a₂ := (tree b L 0).opp_lt
  have c₁ := (tree c L 0).out_lt
  have c₂ := (tree c L 0).opp_lt
  unfold newColor at he
  unfold newRank
  by_cases hb : 2^L < lastOne b k
  · rw [if_pos hb] at he ⊢
    by_cases hc : 2^L < lastOne c k
    · rw [if_pos hc] at he ⊢; omega
    rw [if_neg hc] at he
    split at he <;> omega
  rw [if_neg hb] at he ⊢
  by_cases hc : 2^L < lastOne c k
  · rw [if_pos hc] at he
    split at he <;> omega
  rw [if_neg hc] at he ⊢
  cases h₁ : b (2^L) <;> cases h₂ : c (2^L) <;>
    simp only [h₁,h₂,Bool.false_eq_true,if_false,if_true] at he ⊢
  · exact he
  · exact False.elim (no_collision h₂ h₁ hn.symm he.symm)
  · exact False.elim (no_collision h₁ h₂ hn he)

theorem save_one (hL : 0 < L) (hk : 2^L ≤ k) :
    Periodic k L k (diameter k L) (period k L) := by
  let c (b : ℕ → Bool) : Fin k := ⟨newColor k L b,newColor_lt hk b⟩
  exact by_descent hL (by simp) c (newRank k L) (newRank_good hk)
    (fun b b' _ _ hn he ↦ newColor_ok b b' hn (congrArg Fin.val he))

end Scale
