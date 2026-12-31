module

public import Nilsson.Cube
public import Nilsson.Digits
import Mathlib.Tactic.Ring

/-! Construction of the top binary tensor in the proof of lem:digits. -/
public section
namespace Nilsson.Digits
open scoped fwdDiff
open Function
variable {E : Type*} [AddCommGroup E]

theorem cube_diff (F : E → ℤ) (n : ℕ) (v : Fin n → E) (x : E) :
    cube (Δ_[x] F) n v = Δ_[x] (cube F n v) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    have h : Δ_[v 0] (Δ_[x] F) = Δ_[x] (Δ_[v 0] F) := by
      funext s
      simp only [fwdDiff, add_right_comm s x (v 0)]
      omega
    rw [cube_succ, cube_succ, h, ih]

theorem cube_split (F : E → ℤ) (n : ℕ) (v : Fin n → E) (j : Fin n) (x y s : E) :
    cube F n (update v j (x+y)) s =
    cube F n (update v j x) s + cube F n (update v j y) (s+x) := by
  induction n generalizing F with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      simp only [cube_succ, update_self, Fin.tail_update_zero, cube_diff, fwdDiff, add_assoc]
      omega
    | succ j =>
      simp only [cube_succ, update_of_ne (Fin.succ_ne_zero j).symm, Fin.tail_update_succ]
      exact ih _ _ _

theorem cube_constant (F : E → ℤ) (n : ℕ) (x s : E) :
    cube F n (fun _ => x) s = (Δ_[x]^[n] F) s := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    rw [cube_succ, Function.iterate_succ_apply]
    exact ih _

variable [Module (ZMod 2) E]

def normBit (k : ℕ) (a : ℤ) : ZMod 2 := ↑(a / 2^k)

theorem norm_add (k : ℕ) (a b c : ℤ) (hb : 2^k ∣ b) (hc : 2^k ∣ c)
    (he : 2^(k+1) ∣ a - (b+c)) : normBit k a = normBit k b + normBit k c := by
  obtain ⟨u, rfl⟩ := hb
  obtain ⟨v, rfl⟩ := hc
  obtain ⟨w, hw⟩ := he
  have ha : a = 2^k * (2*w + (u+v)) := by
    rw [sub_eq_iff_eq_add.mp hw, pow_succ]
    ring
  simp only [normBit, ha, Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by decide : (2:ℤ) ≠ 0))]
  simp [show (2 : ZMod 2) = 0 by decide]

section Top
variable (F : E → ℤ) (k : ℕ)
    (h : ∀ v s, (2:ℤ)^(k+1) ∣ cube F (k+3) v s)
include h

omit [Module (ZMod 2) E] in
theorem shift (v : Fin (k+2) → E) (x s : E) :
    (2:ℤ)^(k+1) ∣ cube F (k+2) v (s+x) - cube F (k+2) v s := by
  have hh := h (Fin.cons x v) s
  rw [cube_succ, Fin.cons_zero, Fin.tail_cons, cube_diff] at hh
  exact hh

theorem divisible (v : Fin (k+2) → E) (s : E) :
    (2:ℤ)^k ∣ cube F (k+2) v s := by
  have hh := shift F k h v (v 0) s
  rw [cube_succ, cube_diff] at hh ⊢
  simp only [fwdDiff, add_assoc, ZModModule.add_self, add_zero, pow_succ'] at hh
  obtain ⟨z, hz⟩ := hh
  refine ⟨-z, ?_⟩
  rw [mul_assoc] at hz
  simp only [fwdDiff, mul_neg]
  omega

theorem norm_split (v : Fin (k+2) → E) (i : Fin (k+2)) (x y : E) :
    normBit k (cube F (k+2) (update v i (x+y)) 0) =
    normBit k (cube F (k+2) (update v i x) 0) +
    normBit k (cube F (k+2) (update v i y) 0) := by
  apply norm_add k _ _ _ (divisible F k h _ _) (divisible F k h _ _)
  rw [cube_split, add_sub_add_left_eq_sub]
  exact shift F k h _ _ _

omit h in
theorem norm_scale (G : E → ZMod 2) (add : ∀ x y, G (x+y) = G x + G y)
    (c : ZMod 2) (x : E) : G (c • x) = c • G x := by
  have hz : G 0 = 0 := by simpa [ZModModule.add_self] using add 0 0
  rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) c with rfl | rfl <;> simp [hz]

def fullTensor : MultilinearMap (RingHom.id (ZMod 2)) (fun _ : Fin (k+2) => E) (ZMod 2) :=
  MultilinearMap.mk' (fun v => normBit k (cube F (k+2) v 0))
    (norm_split F k h) (fun v i c x =>
      norm_scale (fun z => normBit k (cube F (k+2) (update v i z) 0))
        (norm_split F k h v i) c x)

omit h in
def firstSlot (S : MultilinearMap (RingHom.id (ZMod 2)) (fun _ : Fin (k+2) => E) (ZMod 2))
    (v : Fin (k+1) → E) : E →ₗ[ZMod 2] ZMod 2 where
  toFun y := S (Fin.cons y v)
  map_add' x y := by simpa only [Fin.update_cons_zero] using S.map_update_add (Fin.cons x v) 0 x y
  map_smul' c x := by
    simpa only [Fin.update_cons_zero, RingHom.id_apply] using S.map_update_smul (Fin.cons x v) 0 c x

omit h in
def dualTensor (S : MultilinearMap (RingHom.id (ZMod 2)) (fun _ : Fin (k+2) => E) (ZMod 2)) :
    MultilinearMap (RingHom.id (ZMod 2)) (fun _ : Fin (k+1) => E) (E →ₗ[ZMod 2] ZMod 2) :=
  MultilinearMap.mk' (firstSlot k S) (by
    intro v i a b
    apply LinearMap.ext
    intro y
    change S (Fin.cons y (update v i (a+b))) =
      S (Fin.cons y (update v i a)) + S (Fin.cons y (update v i b))
    simp only [Fin.cons_update, S.map_update_add]) (by
    intro v i c a
    apply LinearMap.ext
    intro y
    change S (Fin.cons y (update v i (c • a))) =
      c • S (Fin.cons y (update v i a))
    simp only [Fin.cons_update, S.map_update_smul, RingHom.id_apply])

omit h in
theorem encode (a b : ℤ) (hb : 2^k ∣ b) (he : 2^(k+1) ∣ a - b) :
    (a : ZMod (2^(k+1))) = ↑((2^k : ℕ) * (normBit k b).val) := by
  obtain ⟨u, rfl⟩ := hb
  obtain ⟨w, hw⟩ := he
  rw [← Int.cast_natCast, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [normBit, Int.mul_ediv_cancel_left _ (pow_ne_zero _ (by decide : (2:ℤ) ≠ 0)),
    Int.natCast_pow, Nat.cast_ofNat, Int.natCast_mul, ZMod.val_intCast]
  refine ⟨w + u / 2, ?_⟩
  rw [sub_eq_iff_eq_add.mp hw, Int.emod_def, pow_succ]
  ring

/-- All basepoints and all increments, plus the diagonal specialization
needed for the partition-rank transfer. -/
theorem exists_top :
    ∃ T : MultilinearMap (RingHom.id (ZMod 2)) (fun _ : Fin (k+1) => E)
      (E →ₗ[ZMod 2] ZMod 2),
    (∀ x y s, (↑(cube (Δ_[y] F) (k+1) x s) : ZMod (2^(k+1))) =
      ↑((2^k : ℕ) * (T x y).val)) ∧
    (∀ x y, T (fun _ => x) y = ↑((Δ_[x]^[k+1] (Δ_[y] F) 0) / 2^k)) := by
  refine ⟨dualTensor k (fullTensor F k h), ?_, ?_⟩
  · intro x y s
    have he := shift F k h (Fin.cons y x) s 0
    rw [zero_add, cube_succ, Fin.cons_zero, Fin.tail_cons] at he
    have hb := divisible F k h (Fin.cons y x) 0
    rw [cube_succ, Fin.cons_zero, Fin.tail_cons] at hb
    have hv : (dualTensor k (fullTensor F k h)) x y = normBit k (cube F (k+2) (Fin.cons y x) 0) := rfl
    rw [cube_succ, Fin.cons_zero, Fin.tail_cons] at hv
    rw [hv]
    exact encode k _ _ hb he
  · intro x y
    change normBit k (cube F (k+2) (Fin.cons y (fun _ => x)) 0) = _
    rw [cube_succ, Fin.cons_zero, Fin.tail_cons, cube_constant]
    rfl

end Top
end Nilsson.Digits
