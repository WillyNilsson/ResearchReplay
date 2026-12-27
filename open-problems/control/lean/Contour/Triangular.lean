import Contour.Device
import Mathlib.GroupTheory.PGroup

/-!
# Every finite level has a 2-group image

A triangular permutation translates the cursor, preserves equality
of individual tape bits over equal cursors, and preserves equality
of each accumulator bit over equal earlier data. Squaring fixes one
more binary coordinate. This proof works directly on the states.
-/

noncomputable section
open Classical

namespace Contour.Device
open Lamps
variable {n M : ℕ}

private def Agree (k : ℕ) (x y : State n M) :=
  x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2.1 = y.2.2.1 ∧
  ∀ j : Slot M, j.val < k → x.2.2.2 j = y.2.2.2 j

private theorem Agree.mono {k l : ℕ} {x y : State n M}
    (h : Agree k x y) (hle : l ≤ k) : Agree l x y :=
  ⟨h.1,h.2.1,h.2.2.1,fun j hj ↦ h.2.2.2 j (hj.trans_le hle)⟩

private structure Tri (g : Level n M) : Prop where
  shift : ∃ c : Cursor n, ∀ x, (g x).1 = x.1+c
  tape : ∀ i x y, x.1 = y.1 → ((g x).2.1 i = (g y).2.1 i ↔ x.2.1 i = y.2.1 i)
  tags : ∀ x, (g x).2.2.1 = x.2.2.1
  bits : ∀ j x y, Agree j.val x y → ((g x).2.2.2 j = (g y).2.2.2 j ↔ x.2.2.2 j = y.2.2.2 j)

namespace Tri
variable {g h : Level n M}

private theorem one : Tri (1 : Level n M) where
  shift := ⟨0,fun _ ↦ (add_zero _).symm⟩
  tape := fun _ _ _ _ ↦ Iff.rfl
  tags := fun _ ↦ rfl
  bits := fun _ _ _ _ ↦ Iff.rfl

private theorem cursor (hg : Tri g) {x y : State n M} (h : x.1 = y.1) :
    (g x).1 = (g y).1 := by
  obtain ⟨c,hc⟩ := hg.shift
  rw [hc,hc,h]

private theorem preserves (hg : Tri g) {k : ℕ} {x y : State n M}
    (h : Agree k x y) : Agree k (g x) (g y) := by
  refine ⟨hg.cursor h.1,?_,by rw [hg.tags,hg.tags,h.2.2.1],?_⟩
  · funext i
    exact (hg.tape i x y h.1).mpr (congrFun h.2.1 i)
  intro j hj
  exact (hg.bits j x y (h.mono hj.le)).mpr (h.2.2.2 j hj)

private theorem mul (hg : Tri g) (hh : Tri h) : Tri (g*h) where
  shift := by
    obtain ⟨c,hc⟩ := hg.shift
    obtain ⟨d,hd⟩ := hh.shift
    exact ⟨d+c,fun x ↦ by rw [Equiv.Perm.mul_apply,hc,hd,add_assoc]⟩
  tape i x y hxy :=
    (hg.tape i _ _ (hh.cursor hxy)).trans (hh.tape i x y hxy)
  tags x := (hg.tags (h x)).trans (hh.tags x)
  bits j x y hxy :=
    (hg.bits j _ _ (hh.preserves hxy)).trans (hh.bits j x y hxy)

private theorem pow (hg : Tri g) (k : ℕ) : Tri (g^k) := by
  induction k with
  | zero => rw [pow_zero]; exact one
  | succ k ih => rw [pow_succ]; exact ih.mul hg

private theorem inv [NeZero n] (hg : Tri g) : Tri g⁻¹ := by
  have he : g^(orderOf g-1) = g⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [←pow_succ,Nat.sub_add_cancel (orderOf_pos g),pow_orderOf_eq_one]
  rw [←he]
  exact hg.pow _

private theorem shiftTri (n M : ℕ) : Tri (T n M) where
  shift := ⟨-1,fun _ ↦ sub_eq_add_neg _ _⟩
  tape := fun _ _ _ _ ↦ Iff.rfl
  tags := fun _ ↦ rfl
  bits := fun _ _ _ _ ↦ Iff.rfl

private theorem lamp_bits (j : Slot M) (p : Word n) (f : Tags (Word n) M)
    (v w : Bits M) (h : ∀ i : Slot M, i.val < j.val → v i = w i) :
    act p f v j = act p f w j ↔ v j = w j := by
  by_cases ha : Active p f j
  · have hj : 0 < j.val := by
      by_contra! h
      have hp : prev j = j := Fin.ext (by simp only [prev]; omega)
      exact ha.2 (hp.symm ▸ ha.1)
    have h' := h (prev j) (by simp only [prev]; omega)
    simp only [act,trigger,h']
    split <;> simp
  simp [act,trigger,ha]

private theorem switchTri (n M : ℕ) : Tri (W n M) where
  shift := ⟨0,fun _ ↦ (add_zero _).symm⟩
  tape i x y hxy := by
    simp only [W_apply,flip,hxy]
    split <;> simp
  tags x := by simp only [W_apply,update]; split <;> rfl
  bits j x y hxy := by
    simp only [W_apply,update,hxy.1,hxy.2.1]
    split
    · simp only [lamp_apply,hxy.2.2.1]
      exact lamp_bits _ _ _ _ _ hxy.2.2.2
    exact Iff.rfl

private theorem bool_step {u v w : Bool} (h : v = w ↔ u = v) : w = u := by
  cases u <;> cases v <;> cases w <;> simp_all

private theorem fix_cursor (hg : Tri g) (x : State n M) :
    ((g^(4*n)) x).1 = x.1 := by
  obtain ⟨c,hc⟩ := hg.shift
  have aux (l : ℕ) : ((g^l) x).1 = x.1 + (l : Cursor n)*c := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,hc,ih,Nat.cast_succ,add_mul,one_mul,add_assoc]
  rw [aux,ZMod.natCast_self,zero_mul,add_zero]

private theorem fix_base (hg : Tri g) (hfix : ∀ x, (g x).1 = x.1) (x : State n M) :
    Agree 0 ((g^2) x) x := by
  rw [sq,Equiv.Perm.mul_apply]
  refine ⟨by rw [hfix,hfix],?_,by rw [hg.tags,hg.tags],by intros; omega⟩
  funext i
  exact bool_step (hg.tape i x (g x) (hfix x).symm)

private theorem fix_next (hg : Tri g) {k : ℕ} (hfix : ∀ x, Agree k (g x) x)
    (x : State n M) : Agree (k+1) ((g^2) x) x := by
  rw [sq,Equiv.Perm.mul_apply]
  have h := hfix x
  have h' := hfix (g x)
  refine ⟨h'.1.trans h.1,h'.2.1.trans h.2.1,h'.2.2.1.trans h.2.2.1,?_⟩
  intro j hj
  have hxy : Agree j.val x (g x) :=
    ⟨h.1.symm,h.2.1.symm,h.2.2.1.symm,fun i hi ↦ (h.2.2.2 i (by omega)).symm⟩
  exact bool_step (hg.bits j x (g x) hxy)

private theorem power_two (hg : Tri g) {r : ℕ} (hn : 4*n = 2^r) :
    ∃ k : ℕ, g^(2^k) = 1 := by
  have main (k : ℕ) (x : State n M) : Agree k ((g^(2^(r+1+k))) x) x := by
    induction k generalizing x with
    | zero =>
      rw [add_zero,pow_succ,←hn,pow_mul]
      exact (hg.pow _).fix_base hg.fix_cursor x
    | succ k ih =>
      rw [← Nat.add_assoc,pow_succ,pow_mul]
      exact (hg.pow _).fix_next ih x
  refine ⟨r+1+(M+1),?_⟩
  apply Equiv.Perm.ext
  intro x
  have ht := main (M+1) x
  exact Prod.ext ht.1 (Prod.ext ht.2.1 (Prod.ext ht.2.2.1 (funext fun j ↦ ht.2.2.2 j j.isLt)))

end Tri

theorem level_two [NeZero n] {r : ℕ} (hn : 4*n = 2^r)
    {G : Type} [Group G] {a b : G} (hgen : Subgroup.closure ({a,b} : Set G) = ⊤)
    (f : G →* Level n M) (ha : f a = T n M ∨ f a = 1)
    (hb : f b = W n M ∨ f b = 1) : IsPGroup 2 f.range := by
  have aux (x : G) : Tri (f x) := by
    have hx : x ∈ Subgroup.closure ({a,b} : Set G) := hgen ▸ Subgroup.mem_top x
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      simp at hx
      rcases hx with h|h <;> subst x
      · rcases ha with h|h <;> rw [h]
        · exact Tri.shiftTri _ _
        exact Tri.one
      rcases hb with h|h <;> rw [h]
      · exact Tri.switchTri _ _
      exact Tri.one
    | one => rw [map_one]; exact Tri.one
    | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy
    | inv x _ hx => rw [map_inv]; exact hx.inv
  intro y
  obtain ⟨x,hx⟩ := y.property
  obtain ⟨k,hk⟩ := (aux x).power_two hn
  exact ⟨k, Subtype.ext (show y.val^(2^k) = 1 by rw [←hx,hk])⟩

end Contour.Device
