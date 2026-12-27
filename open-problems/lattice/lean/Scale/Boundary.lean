import Scale.Cone

/-! Unit cubical boundary, with coefficients in characteristic two. -/
namespace Scale.Parity
open Finset
variable {k : ℕ}

abbrev Axes (k : ℕ) := Finset (Fin k)
abbrev Faces (k : ℕ) (A : Type) := Point k → Axes k → A

def inc (a : Point k) (i : Fin k) (t : ℕ) : Point k :=
  fun j ↦ if j=i then a j + t else a j

@[simp] theorem inc_zero (a : Point k) (i : Fin k) : inc a i 0 = a := by
  ext j
  simp [inc]

theorem inc_comm (a : Point k) (i j : Fin k) (s t : ℕ) :
    inc (inc a i s) j t = inc (inc a j t) i s := by
  funext u
  unfold inc
  split_ifs <;> omega

/-- A unit face is specified by its lower corner and its active axes. -/
def Within (a : Point k) (I : Axes k) (x : Point k) :=
  ∀ j, x j=a j ∨ (j∈I ∧ x j=a j+1)

theorem within_lower {a x : Point k} {i : Fin k} {I : Axes k}
    (h : Within a (I.erase i) x) : Within a I x := by
  intro j
  rcases h j with e|⟨he,hx⟩
  · exact .inl e
  exact .inr ⟨(mem_erase.mp he).2,hx⟩

theorem within_upper {a x : Point k} {i : Fin k} {I : Axes k}
    (hi : i ∈ I) (h : Within (inc a i 1) (I.erase i) x) : Within a I x := by
  intro j
  by_cases e : j=i
  · subst j
    exact .inr ⟨hi,by simpa [inc] using h i⟩
  simpa [inc,e] using h j

def bd (G : Faces k F) (a : Point k) (I : Axes k) :=
  ∑ i ∈ I, (G a (I.erase i)+G (inc a i 1) (I.erase i))

theorem bd_add (G H : Faces k F) (a : Point k) (I : Axes k) :
    bd (G+H) a I = bd G a I + bd H a I := by
  unfold bd
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ add_add_add_comm _ _ _ _

@[simp] theorem bd_const (z : F) (a : Point k) (I : Axes k) :
    bd (fun _ _ ↦ z) a I = 0 := by simp [bd]

theorem symm_sum {α : Type} [DecidableEq α] (I : Finset α)
    (f : α → α → F) (hs : ∀ i j, f i j = f j i) :
    ∑ i ∈ I, ∑ j ∈ I.erase i, f i j = 0 := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [sum_insert hx,erase_insert hx]
    have eq (i : α) (hi : i ∈ s) :
        ∑ j ∈ (insert x s).erase i, f i j = f x i + ∑ j ∈ s.erase i, f i j := by
      have ne : x≠i := by rintro rfl; contradiction
      rw [erase_insert_of_ne ne,sum_insert (by simp [hx]),hs i x]
    rw [sum_congr rfl eq,sum_add_distrib,ih,add_zero,twice]

@[simp] theorem bd_twice (G : Faces k F) (a : Point k) (I : Axes k) :
    bd (bd G) a I = 0 := by
  let f (i j : Fin k) :=
    let J := (I.erase i).erase j
    (G a J + G (inc a j 1) J) +
    (G (inc a i 1) J + G (inc (inc a i 1) j 1) J)
  have he (i j : Fin k) : f i j = f j i := by
    unfold f
    rw [erase_right_comm, inc_comm]
    exact add_add_add_comm _ _ _ _
  have ht := symm_sum I f he
  simpa only [bd, ← sum_add_distrib, f] using ht

theorem bd_pick {G : Faces k F} {a : Point k} {I : Axes k}
    (h : bd G a I ≠ 0) :
    ∃ i ∈ I, G a (I.erase i) ≠ 0 ∨ G (inc a i 1) (I.erase i) ≠ 0 := by
  by_contra! hh
  exact h (sum_eq_zero fun i hi ↦ by rw [(hh i hi).1,(hh i hi).2,zero_add])

end Scale.Parity
