import Scale.Grid

/-! A cubical Sperner argument. A labeling with the boundary rules must
give an odd number of full flags (modulo two) in the top dimension. -/
namespace Scale.Parity
open Finset
variable {k N : ℕ}

def active (k n : ℕ) : Axes k := univ.filter fun i ↦ i.val<n

@[simp] theorem active_mem {n : ℕ} (i : Fin k) : i∈active k n ↔ i.val<n :=
  by simp [active]

@[simp] theorem active_zero (k : ℕ) : active k 0 = ∅ := by ext; simp

structure BoundaryRules (D : Data k) (N : ℕ) : Prop where
  bound (x : Point k) : D.label x ≤ k
  lower (x : Point k) (i : Fin k) : x i = 0 → D.label x ≤ i.val
  upper (x : Point k) (i : Fin k) : x i = N → D.label x ≠ i.val

namespace Data
variable (D : Data k)

theorem missing {n j : ℕ} (hj : j ≤ n) {a : Point k} {I : Axes k}
    (h : ∀ x, Within a I x → D.label x ≠ j) :
    D.eval n (full n) a I = 0 := by
  by_contra he
  obtain ⟨V,hV,_,hf⟩ := D.support he
  have hn : V.image D.label ≠ range (n+1) := by
    intro eq
    have hh : j ∈ V.image D.label := by rw [eq]; exact mem_range.mpr (by omega)
    obtain ⟨x,hx,he⟩ := mem_image.mp hh
    exact h x (hV x hx) he
  exact hf (by simp [full,hn])

theorem frozen {a x : Point k} {I : Axes k} {i : Fin k}
    {w : Offsets k N} (hi : i ∉ I) (h : Within (shift a I w) I x) :
    x i=a i := by
  simpa [shift,hi] using h i

theorem upper_zero (hb : BoundaryRules D N) {n : ℕ} {i : Fin k} (hi : i.val ≤ n)
    (I : Axes k) :
    batch N (D.eval n (full n)) (inc 0 i N) (I.erase i) = 0 := by
  unfold batch
  apply sum_eq_zero
  intro w _
  apply D.missing hi
  intro x hx
  exact hb.upper x i (by rw [frozen (notMem_erase i I) hx]; simp [inc])

theorem lower_zero (hb : BoundaryRules D N) {n : ℕ} {i : Fin k} (hi : i.val < n)
    (I : Axes k) :
    batch N (D.eval n (full n)) 0 (I.erase i) = 0 := by
  unfold batch
  apply sum_eq_zero
  intro w _
  apply D.missing (Nat.le_refl n)
  intro x hx
  exact ne_of_lt ((hb.lower x i (frozen (notMem_erase i I) hx)).trans_lt hi)

theorem reduce_full (hb : BoundaryRules D N) (n : ℕ) :
    batch N (D.eval (n+1) (full (n+1))) 0 (active k (n+1)) =
    batch N (D.eval (n+1) (cob (full n))) 0 (active k (n+1)) := by
  apply sum_congr rfl
  intro w _
  apply D.local_eq
  intro V hV
  symm
  apply cob_full
  intro j hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  by_cases hn : n+1 < k
  · let i : Fin k := ⟨n+1,hn⟩
    have hi : i ∉ active k (n+1) := by simp [i]
    exact hb.lower x i (frozen hi (hV _ hx))
  exact (hb.bound x).trans (by omega)

theorem odd_full (hN : (N:F)=1) (hb : BoundaryRules D N) (n : ℕ) (hn : n ≤ k) :
    batch N (D.eval n (full n)) 0 (active k n) = 1 := by
  induction n with
  | zero =>
    have hz : D.label 0 = 0 := by
      by_cases hk : 0<k
      · exact Nat.eq_zero_of_le_zero (hb.lower 0 ⟨0,hk⟩ rfl)
      have := hb.bound 0
      omega
    have apex : D.apex 0 ∅ = 0 := by
      funext j
      simpa using D.inside 0 ∅ j
    have h0 (w : Offsets k N) : shift 0 ∅ w = 0 := by ext; simp [shift]
    simp [batch,h0,eval,apex,hz,full,range_add_one,Offsets,nsmul_eq_mul,hN]
  | succ n ih =>
    rw [D.reduce_full hb,D.stokes,batch_bd hN]
    let i : Fin k := ⟨n,by omega⟩
    have hi : i∈active k (n+1) := by simp [i]
    have cut : (active k (n+1)).erase i = active k n := by
      ext j
      simp only [mem_erase,active_mem,ne_eq,← Fin.val_inj]
      change (j.val ≠ n ∧ j.val<n+1) ↔ _
      omega
    rw [sum_eq_single_of_mem i hi]
    · rw [D.upper_zero hb (i:=i) (n:=n) le_rfl,cut,add_zero]
      exact ih (by omega)
    intro j hj hj'
    have h₁ := (active_mem j).mp hj
    have h₂ : j.val ≠ n := fun e ↦ hj' (Fin.ext e)
    rw [D.upper_zero hb (i:=j) (n:=n) (by omega),
      D.lower_zero hb (i:=j) (n:=n) (by omega),zero_add]

theorem obstruction (hN : (N:F)=1) (hb : BoundaryRules D N) : False := by
  have h := D.odd_full hN hb k le_rfl
  simp [batch,top_zero] at h

end Data
end Scale.Parity
