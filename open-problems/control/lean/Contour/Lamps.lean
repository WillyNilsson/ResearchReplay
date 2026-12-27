import Contour.Forest

/-!
# Large girth from triangular binary switches

A fixed label string specifies a block. At an active slot an involution
adds the previous bit to the current bit. Adjacent slots never activate
for the same letter. A reduced word can be read in its own block, moving
a leading one from slot zero to the slot indexed by its length.
-/

noncomputable section
open Classical

namespace Contour
namespace Lamps

abbrev Slot (M : ℕ) := Fin (M+1)
abbrev Tags (α : Type) (M : ℕ) := Slot M → Option α
abbrev Bits (M : ℕ) := Slot M → Bool
abbrev Box (α : Type) (M : ℕ) := Tags α M × Bits M

variable {α : Type} {M : ℕ}

def prev (j : Slot M) : Slot M := ⟨j.val-1, by omega⟩

def Active (a : α) (f : Tags α M) (j : Slot M) :=
  f j = some a ∧ f (prev j) ≠ some a

def trigger (a : α) (f : Tags α M) (v : Bits M) (j : Slot M) :=
  Active a f j ∧ v (prev j) = true

def act (a : α) (f : Tags α M) (v : Bits M) : Bits M :=
  fun j ↦ if trigger a f v j then !(v j) else v j

theorem act_twice (a : α) (f : Tags α M) (v : Bits M) :
    act a f (act a f v) = v := by
  funext j
  by_cases h : Active a f j
  · have hh : ¬Active a f (prev j) := fun h' ↦ h.2 h'.1
    by_cases hv : v (prev j) = true <;> simp [act,trigger,h,hh,hv]
  simp [act,trigger,h]

/-- Every label determines an involution of the same finite state space. -/
def lamp (M : ℕ) (a : α) : Equiv.Perm (Box α M) where
  toFun x := (x.1,act a x.1 x.2)
  invFun x := (x.1,act a x.1 x.2)
  left_inv x := by simp [act_twice]
  right_inv x := by simp [act_twice]

@[simp] theorem lamp_apply (a : α) (x : Box α M) :
    lamp M a x = (x.1,act a x.1 x.2) := rfl

theorem lamp_square (a : α) : lamp M a * lamp M a = 1 := by
  ext x : 1
  simp [Equiv.Perm.mul_apply, act_twice]

theorem lamp_double (a : α) (x : Box α M) : lamp M a (lamp M a x) = x := by
  simp [act_twice]

/-- The gate for the head letter sits one slot above all gates for the tail. -/
private inductive Matches (f : Tags α M) : List α → Prop
  | nil : Matches f []
  | cons {a w} (h : w.length < M) (hw : Matches f w)
      (ha : Active a f ⟨w.length+1,by omega⟩) : Matches f (a::w)

private theorem Matches.congr {f g : Tags α M} {w : List α}
    (h : Matches f w) (he : ∀ j : Slot M, j.val ≤ w.length → g j = f j) :
    Matches g w := by
  induction h with
  | nil => exact .nil
  | @cons a w hl _ ha ih =>
    refine .cons hl (ih fun j hj ↦ he j (by simp; omega)) ?_
    unfold Active at ha ⊢
    rw [he _ (by simp),he _ (by simp [prev])]
    exact ha

private theorem matching {w : List α} (hw : w.IsChain (· ≠ ·)) (hm : w.length ≤ M) :
    ∃ f : Tags α M, Matches f w ∧ f ⟨w.length,by omega⟩ = w.head? := by
  induction w with
  | nil => exact ⟨fun _ ↦ none,.nil,rfl⟩
  | cons a w ih =>
    have hl : w.length < M := by simpa using hm
    obtain ⟨f,hf,head⟩ := ih hw.tail hl.le
    let j : Slot M := ⟨w.length+1, by omega⟩
    let g : Tags α M := fun i ↦ if i = j then some a else f i
    have eq (i : Slot M) (hi : i.val ≤ w.length) : g i = f i := by
      have hn : i ≠ j := by intro h; rw [h] at hi; simp [j] at hi
      exact if_neg hn
    have hn : w.head? ≠ some a := by
      cases w with
      | nil => simp
      | cons b w =>
        have hab := (List.isChain_cons_cons.mp hw).1
        simp [Ne.symm hab]
    have active : Active a g j := by
      refine ⟨if_pos rfl,?_⟩
      rw [eq _ (by simp [j,prev])]
      have hp : prev j = ⟨w.length,by omega⟩ := Fin.ext (by simp [j,prev])
      rw [hp,head]
      exact hn
    exact ⟨g,.cons hl (hf.congr eq) active,if_pos rfl⟩

def seed (M : ℕ) : Bits M := fun j ↦ decide (j.val = 0)

/-- At and above height n, exactly the bit in slot n is one. -/
private def Leading (n : ℕ) (v : Bits M) :=
  ∀ j : Slot M, n ≤ j.val → v j = decide (j.val = n)

private theorem advance {n : ℕ} (hn : n < M) {a : α} {f : Tags α M} {v : Bits M}
    (ha : Active a f ⟨n+1,by omega⟩) (hv : Leading n v) :
    Leading (n+1) (act a f v) := by
  intro j hj
  have hp : n ≤ (prev j).val := by simp only [prev]; omega
  by_cases he : j.val = n+1
  · have hj' : j = ⟨n+1,by omega⟩ := Fin.ext he
    have hact : Active a f j := hj'.symm ▸ ha
    have hv' : v (prev j) = true := by rw [hv _ hp]; simp [prev,he]
    have hv'' : v j = false := by rw [hv _ (by omega)]; simp [he]
    simp [act,trigger,hact,hv',hv'',he]
  have hp' : (prev j).val ≠ n := by simp only [prev]; omega
  have hv' : v (prev j) = false := by rw [hv _ hp]; simp [hp']
  have hv'' : v j = false := by rw [hv _ (by omega)]; simp [show j.val ≠ n by omega]
  simp [act,trigger,he,hv',hv'']

private theorem Matches.leading {f : Tags α M} {w : List α} (h : Matches f w) :
    ∃ v, (w.map (lamp M)).prod (f,seed M) = (f,v) ∧ Leading w.length v := by
  induction h with
  | nil => exact ⟨seed M, rfl, fun _ _ ↦ rfl⟩
  | @cons a w hl _ ha ih =>
    obtain ⟨v,hv,ht⟩ := ih
    refine ⟨_,?_,advance hl ha ht⟩
    rw [List.map_cons,List.prod_cons,Equiv.Perm.mul_apply,hv,lamp_apply]

theorem girth (α : Type) (M : ℕ) : Girth (lamp (α := α) M) M := by
  intro w hn hm hw he
  obtain ⟨f,hf,_⟩ := matching hw hm
  obtain ⟨v,hv,ht⟩ := hf.leading
  rw [he, Equiv.Perm.one_apply] at hv
  have eq := (Prod.mk.inj hv).2
  rw [←eq] at ht
  have hh := ht ⟨w.length, by omega⟩ le_rfl
  simp [seed,hn] at hh

end Lamps
end Contour
