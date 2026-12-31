module

public import Nilsson.AffineWords

/-! The two commuting types of generators and their cubical boundary.
Calculations use the actual generator differences, without logarithms. -/
@[expose] public section
noncomputable section
namespace Nilsson.Affine
open Module exteriorPower Letter

variable {m : ℕ}

def G (a : Fin m) : V m →ₗ[ℚ] V m := LinearMap.pi fun l =>
  match l with
  | o => φ o
  | f i => φ (f i) + if a = i then φ o else 0
  | h i => φ (h i) + (if a = i then φ (u a) else 0) +
      (if a.val + 1 = i.val then φ (f a) else 0)
  | u i => φ (u i)

def K (a : Fin m) : V m →ₗ[ℚ] V m := LinearMap.pi fun l =>
  match l with
  | h i => φ (h i) + if a = i then φ o else 0
  | _ => φ l

def dg (a : Fin m) : D m →ₗ[ℚ] D m := exteriorPower.map (m+2) (G a) - LinearMap.id
def dk (a : Fin m) : D m →ₗ[ℚ] D m := exteriorPower.map (m+2) (K a) - LinearMap.id

abbrev Chain (m : ℕ) := (Fin m → D m) × (Fin m → D m)

def boundary (A : Chain m) : D m := (∑ i, dg i (A.1 i)) + (∑ i, dk i (A.2 i))

@[simp] theorem boundary_zero : boundary (0 : Chain m) = 0 := by simp [boundary]

theorem boundary_add (A B : Chain m) : boundary (A+B) = boundary A + boundary B := by
  simp only [boundary, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add,
    Finset.sum_add_distrib]
  abel

theorem boundary_sub (A B : Chain m) : boundary (A-B) = boundary A - boundary B := by
  simp only [boundary, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, map_sub,
    Finset.sum_sub_distrib]
  abel

theorem boundary_smul (c : ℚ) (A : Chain m) : boundary (c • A) = c • boundary A := by
  simp only [boundary, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul,
    Finset.smul_sum, smul_add]

def onG (a : Fin m) (x : D m) : Chain m := (Pi.single a x,0)
def onK (a : Fin m) (x : D m) : Chain m := (0,Pi.single a x)

@[simp] theorem boundary_G (a : Fin m) (x : D m) : boundary (onG a x) = dg a x := by
  simp [boundary,onG,Pi.single_apply,apply_ite]

@[simp] theorem boundary_K (a : Fin m) (x : D m) : boundary (onK a x) = dk a x := by
  simp [boundary,onK,Pi.single_apply,apply_ite]

theorem G_pull (a : Fin m) (l : Letter m) (hl : ∀ i, l ≠ h i) :
    (φ l).comp (G a) = φ l ∨ (φ l).comp (G a) = φ l + φ o := by
  cases l with
  | h i => exact (hl i rfl).elim
  | f i =>
    change φ (f i) + (if a = i then φ o else 0) = _ ∨
      φ (f i) + (if a = i then φ o else 0) = _
    split <;> simp
  | _ => exact Or.inl rfl

theorem K_pull (a : Fin m) (l : Letter m) :
    (φ l).comp (K a) = φ l ∨ (φ l).comp (K a) = φ l + φ o := by
  cases l with
  | h i =>
    change φ (h i) + (if a = i then φ o else 0) = _ ∨
      φ (h i) + (if a = i then φ o else 0) = _
    split <;> simp
  | _ => exact Or.inl rfl

theorem central_zero (a : Fin m) (w : Word m) (hw : w 0 = o) (x : D m) :
    coeff w (dk a x) = 0 := by
  rw [dk, LinearMap.sub_apply, LinearMap.id_apply, map_sub, natural, sub_eq_zero]
  unfold coeff
  congr 1
  apply ignore_first
  · rw [Function.comp_apply, hw]
    rfl
  · intro i
    rw [Function.comp_apply, Function.comp_apply, hw]
    exact K_pull a _

/-- In a coefficient containing the constant parameter and one vertical
factor only a single change can contribute. -/
theorem one_vertical (a i : Fin m) (p : Fin (m+2)) (w : Word m) (hw : w 0 = o)
    (hp : w p = h i) (hs : ∀ t, t ≠ p → ∀ j, w t ≠ h j) (x : D m) :
    coeff w (dg a x) =
      (if a = i then coeff (Function.update w p (u a)) x else 0) +
      (if a.val+1 = i.val then coeff (Function.update w p (f a)) x else 0) := by
  let b := alternatingMapToDual ℚ (V m) (m+2)
  let v := φ ∘ w
  let z := Function.update v p ((φ (h i)).comp (G a))
  have h0 : (0 : Fin (m+2)) ≠ p := by
    rintro rfl
    rw [hw] at hp
    contradiction
  have z0 : z 0 = φ o := by simp only [z,Function.update_of_ne h0,v,Function.comp_apply,hw]
  have he : b (fun t => (φ (w t)).comp (G a)) = b z := by
    apply ignore_first
    · rw [z0,hw]; rfl
    intro t
    by_cases ht : t = p
    · subst t
      left
      simp only [hp,z,Function.update_self]
    rw [z0]
    simp only [z,Function.update_of_ne ht,v,Function.comp_apply]
    exact G_pull a _ (hs _ ht)
  rw [dg, LinearMap.sub_apply, LinearMap.id_apply, map_sub, natural, he]
  have ez : z = Function.update v p (v p + (if a = i then φ (u a) else 0) +
      (if a.val+1 = i.val then φ (f a) else 0)) := by
    have e : v p = φ (h i) := by simp only [v,Function.comp_apply,hp]
    rw [e]
    rfl
  have et (l : Letter m) : b (Function.update v p (φ l)) = coeff (Function.update w p l) := by
    unfold coeff
    congr 1
    funext t
    by_cases ht : t = p
    · subst t; simp
    simp [v, ht]
  rw [ez, b.map_update_add, b.map_update_add, Function.update_eq_self,
    LinearMap.add_apply, LinearMap.add_apply]
  have hv : b v = coeff w := rfl
  rw [hv]
  split <;> split <;> simp [et,add_sub_right_comm]

theorem eval_ite (p : Prop) [Decidable p] (a b : Dual ℚ (V m)) (x : V m) :
    (if p then a else b) x = if p then a x else b x := by split <;> rfl

@[simp] theorem G_o (a : Fin m) : G a (e o) = e o + e (f a) := by
  ext l
  cases l <;> simp only [G, LinearMap.pi_apply, LinearMap.add_apply, eval_ite,
    LinearMap.zero_apply, eval] <;> simp [e, Pi.single_apply, eq_comm]

@[simp] theorem G_h (a i : Fin m) : G a (e (h i)) = e (h i) := by
  ext l
  cases l <;> simp only [G, LinearMap.pi_apply, LinearMap.add_apply, eval_ite,
    LinearMap.zero_apply, eval] <;> simp [e, Pi.single_apply]

theorem G_u (a i : Fin m) : G a (e (u i)) =
    e (u i) + if a = i then e (h a) else 0 := by
  ext l
  cases l <;> simp only [G, LinearMap.pi_apply, LinearMap.add_apply, eval_ite,
    LinearMap.zero_apply, eval] <;> simp [e, Pi.single_apply]
  all_goals split_ifs <;> simp_all [eq_comm]

theorem G_f_other (a i : Fin m) (hi : a ≠ i) : G a (e (f i)) = e (f i) := by
  ext l
  cases l <;> simp only [G, LinearMap.pi_apply, LinearMap.add_apply, eval_ite,
    LinearMap.zero_apply, eval] <;> simp [e, Pi.single_apply, hi]

theorem G_f_next (a b : Fin m) (hb : a.val+1 = b.val) :
    G a (e (f a)) = e (f a) + e (h b) := by
  ext l
  cases l <;> simp only [G, LinearMap.pi_apply, LinearMap.add_apply, eval_ite,
    LinearMap.zero_apply, eval] <;> simp [e, Pi.single_apply, hb, Fin.ext_iff, eq_comm]

theorem G_f_last (a : Fin m) (ha : a.val+1 = m) : G a (e (f a)) = e (f a) := by
  ext l
  cases l <;> simp only [G, LinearMap.pi_apply, LinearMap.add_apply, eval_ite,
    LinearMap.zero_apply, eval] <;> simp [e, Pi.single_apply, ha,
    show ∀ i : Fin m, m ≠ i.val from fun _ => by omega]

@[simp] theorem K_o (a : Fin m) : K a (e o) = e o + e (h a) := by
  ext l
  cases l <;> simp only [K, LinearMap.pi_apply, LinearMap.add_apply, eval_ite,
    LinearMap.zero_apply, eval] <;> simp [e, Pi.single_apply, eq_comm]

theorem K_other (a : Fin m) (l : Letter m) (hl : l ≠ o) : K a (e l) = e l := by
  ext i
  cases i <;> simp only [K, LinearMap.pi_apply, LinearMap.add_apply, eval_ite,
    LinearMap.zero_apply, eval] <;> simp [e, Pi.single_apply, Ne.symm hl]

end Nilsson.Affine
