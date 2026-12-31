module

public import Nilsson.AffineFill
import Mathlib.Tactic.Abel

/-!
The other first- and second-stage coefficient tests. These computations
work on arbitrary chain lifts, including every correction in F¹.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine
open Module exteriorPower Letter

variable {m : ℕ}

def two (x : D m) (a b : Dual ℚ (V m)) : ℚ :=
  alternatingMapToDual ℚ (V m) (m+2) (word a b (φ ∘ u)) x

theorem two_left (x : D m) (a b c : Dual ℚ (V m)) :
    two x (a+b) c = two x a c + two x b c := by
  let T := alternatingMapToDual ℚ (V m) (m+2)
  have he : T (word (a+b) c (φ ∘ u)) = T (word a c (φ ∘ u)) + T (word b c (φ ∘ u)) := by
    apply one_change T 0
    · rfl
    intro t
    exact Fin.cases (by simp) (fun _ _ => ⟨rfl,rfl⟩) t
  exact DFunLike.congr_fun he x

theorem two_right (x : D m) (a b c : Dual ℚ (V m)) :
    two x a (b+c) = two x a b + two x a c := by
  let T := alternatingMapToDual ℚ (V m) (m+2)
  have he : T (word a (b+c) (φ ∘ u)) = T (word a b (φ ∘ u)) + T (word a c (φ ∘ u)) := by
    apply one_change T (Fin.succ 0)
    · rfl
    intro t
    refine Fin.cases (by intro _; exact ⟨rfl,rfl⟩) (fun k => ?_) t
    exact Fin.cases (by simp) (fun _ _ => ⟨rfl,rfl⟩) k
  exact DFunLike.congr_fun he x

theorem two_swap (x : D m) (a b : Dual ℚ (V m)) : two x a b = -two x b a := by
  let t := word b a (φ ∘ u)
  have he : word a b (φ ∘ u) = t ∘ Equiv.swap 0 (Fin.succ 0) := by
    apply word_ext
    · rw [Function.comp_apply, Equiv.swap_apply_left]; rfl
    · rw [Function.comp_apply, Equiv.swap_apply_right]; rfl
    intro i
    rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (slot_ne_zero i) (slot_ne_one i)]
    rfl
  unfold two
  rw [he, (alternatingMapToDual ℚ (V m) (m+2)).map_swap _ (Fin.succ_ne_zero _).symm]
  rfl

@[simp] theorem two_self (x : D m) (a : Dual ℚ (V m)) : two x a a = 0 := by
  unfold two
  rw [(alternatingMapToDual ℚ (V m) (m+2)).map_eq_zero_of_eq _
    (i := 0) (j := Fin.succ 0) rfl (Fin.succ_ne_zero _).symm]
  rfl

@[simp] theorem two_u (x : D m) (a : Dual ℚ (V m)) (i : Fin m) : two x a (φ (u i)) = 0 := by
  unfold two
  rw [(alternatingMapToDual ℚ (V m) (m+2)).map_eq_zero_of_eq _
    (i := slot i) (j := Fin.succ 0) rfl (slot_ne_one _)]
  rfl

theorem two_full (x : D m) (a b : Letter m) :
    coeff (full a b) x = two x (φ a) (φ b) := by
  have he : φ ∘ full a b = word (φ a) (φ b) (φ ∘ u) := by
    apply word_ext
    · rfl
    · rfl
    intro _; rfl
  rw [coeff,he]
  rfl

theorem two_pull (L : V m →ₗ[ℚ] V m) (hl : ∀ t, (φ (u t)).comp L = φ (u t))
    (x : D m) (a b : Letter m) :
    coeff (full a b) (exteriorPower.map (m+2) L x) =
      two x ((φ a).comp L) ((φ b).comp L) := by
  have he : (fun t => (φ (full a b t)).comp L) =
      word ((φ a).comp L) ((φ b).comp L) (φ ∘ u) := by
    apply word_ext
    · rfl
    · rfl
    exact hl
  rw [natural,he]
  rfl

theorem two_G (a : Fin m) (x : D m) (p q : Letter m) :
    coeff (full p q) (dg a x) =
      two x ((φ p).comp (G a)) ((φ q).comp (G a)) - two x (φ p) (φ q) := by
  rw [dg,LinearMap.sub_apply,LinearMap.id_apply,map_sub,two_pull _ (fun _ => rfl),two_full]

theorem two_K (a : Fin m) (x : D m) (p q : Letter m) :
    coeff (full p q) (dk a x) =
      two x ((φ p).comp (K a)) ((φ q).comp (K a)) - two x (φ p) (φ q) := by
  rw [dk,LinearMap.sub_apply,LinearMap.id_apply,map_sub,two_pull _ (fun _ => rfl),two_full]

theorem pull_f (a i : Fin m) : (φ (f i)).comp (G a) =
    φ (f i) + (if a = i then φ o else 0) := rfl
theorem pull_h (a i : Fin m) : (φ (h i)).comp (G a) =
    φ (h i) + (if a = i then φ (u a) else 0) +
      (if a.val+1 = i.val then φ (f a) else 0) := rfl

/-- All base-parameter coefficients with one vertical test and the
remaining parameters present. -/
theorem diagonal_test (A : Chain m) (j i : Fin m) (hj : j.val+1 = i.val) :
    coeff (full o (h i)) (boundary A) = J A j j := by
  have he (a : Fin m) (x : D m) :
      coeff (full o (h i)) (dg a x) = if a = j then coeff (topWord j) x else 0 := by
    rw [two_G,pull_h]
    have e : (φ o).comp (G a) = φ o := rfl
    rw [e]
    change _ = if a = j then coeff (full o (f j)) x else _
    rw [two_full]
    by_cases h : a = j
    · subst a
      simp [hj,show j ≠ i by omega,two_right]
    · have h' : a.val+1 ≠ i.val := by omega
      rw [ite_eq_right h,ite_eq_right h',add_zero]
      split <;> simp [two_right]
  simp only [boundary,map_add,map_sum,central_zero _ (full o (h i)) rfl,he]
  simp [J]

theorem symmetry_test (A : Chain m) (j k : Fin m) (hjk : j ≠ k) :
    coeff (full (f j) (f k)) (boundary A) = J A j k - J A k j := by
  have he (a : Fin m) (x : D m) : coeff (full (f j) (f k)) (dg a x) =
      (if a = j then coeff (topWord k) x else 0) -
      (if a = k then coeff (topWord j) x else 0) := by
    rw [two_G,pull_f,pull_f]
    change _ = (if a = j then coeff (full o (f k)) x else 0) -
      (if a = k then coeff (full o (f j)) x else 0)
    rw [two_full,two_full]
    by_cases ha : a = j
    · subst a; simp [hjk,two_left]
    by_cases hk : a = k
    · subst a; simp [Ne.symm hjk,two_right,two_swap x (φ (f j)) (φ o)]
    simp [ha,hk]
  have hk (a : Fin m) (x : D m) : coeff (full (f j) (f k)) (dk a x) = 0 := by
    rw [two_K]
    exact sub_self _
  simp [boundary,he,hk,Finset.sum_sub_distrib,J]

def d (A : Chain m) (j i : Fin m) := coeff (full o (h i)) (A.1 j)
def b (A : Chain m) (i j : Fin m) := coeff (full o (f j)) (A.2 i)

theorem mixed_G (j i : Fin m) (hi : i.val = 0 ∨ i.val = j.val+1)
    (a : Fin m) (x : D m) : coeff (full (f j) (h i)) (dg a x) =
      if a = j then coeff (full o (h i)) x +
        (if j.val+1 = i.val then coeff (topWord j) x else 0) else 0 := by
  rw [two_G,pull_f,pull_h]
  have et : coeff (topWord j) x = two x (φ o) (φ (f j)) := two_full _ _ _
  rw [two_full,et]
  by_cases ha : a = j
  · subst a
    rw [ite_eq_left rfl,ite_eq_left rfl]
    by_cases hj : j.val+1 = i.val
    · have hne : j ≠ i := by omega
      simp only [ite_eq_left hj,ite_eq_right hne,add_zero,two_right,two_left,two_self]
      abel
    · rw [ite_eq_right hj,ite_eq_right hj,add_zero,add_zero]
      split <;> simp only [two_left,two_right,two_u,add_zero] <;> abel
  · have hne : a.val+1 ≠ i.val := by omega
    rw [ite_eq_right ha,ite_eq_right ha,ite_eq_right hne,add_zero,add_zero]
    split <;> simp [two_right]

theorem mixed_K (j i a : Fin m) (x : D m) : coeff (full (f j) (h i)) (dk a x) =
    if a = i then -coeff (full o (f j)) x else 0 := by
  rw [two_K,two_full]
  have ht : (φ (h i)).comp (K a) = φ (h i) + if a = i then φ o else 0 := rfl
  have hf : (φ (f j)).comp (K a) = φ (f j) := rfl
  rw [ht,hf]
  split <;> simp [two_right,two_swap x (φ (f j)) (φ o)]

theorem mixed_test (A : Chain m) (j i : Fin m) (hi : i.val = 0 ∨ i.val = j.val+1) :
    coeff (full (f j) (h i)) (boundary A) =
      d A j i + (if j.val+1 = i.val then J A j j else 0) - b A i j := by
  simp only [boundary,map_add,map_sum,mixed_G j i hi,mixed_K]
  simp [d,b,J,sub_eq_add_neg]

/-- First-quotient conditions on the full chain. Depth is checked on
ordered pairs separately. -/
structure Tests (r : ℕ) (A : Chain m) : Prop where
  diagonal : ∀ j, j.val+1 < m → J A j j = 0
  symmetric : ∀ j k, J A j k = J A k j
  mixed : ∀ j i, i.val = 0 ∨ i.val = j.val+1 → d A j i = b A i j
  support : ∀ j k, depth j k < r → J A j k = 0

theorem tests_of_boundary {A : Chain m} {r : ℕ} (hr : 2 ≤ r)
    (hA : boundary A ∈ filtration m r) : Tests r A := by
  have vanish (a b : Letter m) : coeff (full a b) (boundary A) = 0 := by
    apply detect _ hA
    rw [full_count]
    have ht (x : Letter m) : tangent x ≤ 1 := by cases x <;> simp [tangent]
    exact (Nat.add_le_add (ht _) (ht _)).trans hr
  have diag (j : Fin m) (hj : j.val+1 < m) : J A j j = 0 := by
    rw [← diagonal_test A j ⟨_,hj⟩ rfl, vanish]
  refine ⟨diag,?_,?_,fun j k h => obstruction A j k h hA⟩
  · intro j k
    by_cases h : j = k
    · rw [h]
    rw [← sub_eq_zero,← symmetry_test A j k h,vanish]
  intro j i hi
  have e := (mixed_test A j i hi).symm.trans (vanish _ _)
  have hz : (if j.val+1 = i.val then J A j j else 0) = 0 := by
    split
    · exact diag j (by omega)
    · rfl
  rwa [hz,add_zero,sub_eq_zero] at e

theorem Survives.tests {r : ℕ} {A : Chain m} (hr : 2 ≤ r)
    (hs : Survives r A) : Tests r A := by
  obtain ⟨X,hX,e⟩ := hs
  have he := tests_of_boundary hr e
  have hh (i : Fin m) : count (full o (h i)) ≤ 1 := by simp [full_count,tangent]
  have hf (i : Fin m) : count (full o (f i)) ≤ 1 := by simp [full_count,tangent]
  have hJ (j k : Fin m) : J (A+X) j k = J A j k := by
    rw [J_add,show J X j k = 0 from detect (hf _) (hX.1 j),add_zero]
  refine ⟨fun j hj => (hJ j j).symm.trans (he.diagonal j hj), ?_, ?_, ?_⟩
  · intro j k
    rw [← hJ,← hJ k j,he.symmetric]
  · intro j i hi
    have hu := he.mixed j i hi
    simpa only [d,b,Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,
      detect (hf j) (hX.2 i),detect (hh i) (hX.1 j),add_zero] using hu
  intro j k hj
  rw [← hJ,he.support _ _ hj]

end Nilsson.Affine
