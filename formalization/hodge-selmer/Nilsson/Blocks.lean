module

public import Nilsson.Obstruction
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! Block amplification in the proof of lem:ramsey in selmer.tex.
Blocks have five coordinates. The two extra indices provide dual
embeddings into the even-weight vectors. -/

@[expose] public section
namespace Nilsson.Obstruction
open Matrix
open scoped Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]
abbrev Idx (I : Type*) := I × Fin 5
abbrev Big (I : Type*) := Matrix (Idx I) (Idx I) F
abbrev Long (I : Type*) := Idx I → F
abbrev inc (a : Fin 3) : Fin 5 := a.castLE (by decide)

def frame (l : I) (t : Fin 5) : Matrix (Idx I) (Fin 3) F :=
  .of fun i a => (Pi.single (l,inc a) 1 - Pi.single (l,t) 1 : Long I) i

abbrev P (l : I) := frame l 3
abbrev D (l : I) := frame l 4

theorem duality (l m : I) : (D l)ᵀ * P m = if l = m then 1 else 0 := by
  ext a b
  change ((Pi.single (l,inc a) 1 - Pi.single (l,4) 1 : Long I) ⬝ᵥ
    (Pi.single (m,inc b) 1 - Pi.single (m,3) 1 : Long I)) = _
  have ha := (show ∀ i, inc i ≠ 3 by decide) a
  have hb := (show ∀ i, inc i ≠ 4 by decide) b
  have he : inc a = inc b ↔ a = b := by simp [inc, Fin.ext_iff]
  by_cases h : l = m
  · subst m
    simp [Pi.single_apply, ha, hb, he,
      Matrix.one_apply, eq_comm]
  · simp [h, Ne.symm h]

def put (l : I) (A : Mat) : Big I := P l * A * (P l)ᵀ

theorem duality' (l m : I) : (P l)ᵀ * D m = if l = m then 1 else 0 := by
  have h := congrArg Matrix.transpose (duality m l)
  simpa only [transpose_mul, transpose_transpose, apply_ite Matrix.transpose,
    transpose_one, transpose_zero, eq_comm] using h

variable (T : Big I →ₗ[F] Big I →ₗ[F] Big I)

def localOp (l : I) : Mat →ₗ[F] Mat →ₗ[F] Mat :=
  LinearMap.mk₂ F (fun A B => (D l)ᵀ * T (put l A) (put l B) * D l)
    (by intros; simp only [put, Matrix.mul_add, Matrix.add_mul, map_add, LinearMap.add_apply])
    (by intros; simp only [put, Matrix.mul_smul, Matrix.smul_mul, map_smul,
      LinearMap.smul_apply])
    (by intros; simp only [put, Matrix.mul_add, Matrix.add_mul, map_add])
    (by intros; simp only [put, Matrix.mul_smul, Matrix.smul_mul, map_smul])

theorem local_diag (hd : ∀ A, T A A = A) (l : I) (A : Mat) : localOp T l A A = A := by
  change (D l)ᵀ * T (put l A) (put l A) * D l = A
  rw [hd, put, ← Matrix.mul_assoc, ← Matrix.mul_assoc, duality, ite_eq_left rfl,
    Matrix.one_mul, Matrix.mul_assoc, duality', ite_eq_left rfl, Matrix.mul_one]

abbrev E (l : I) (a b : Fin 5) : Big I := single (l,a) (l,b) 1

omit [Fintype I] in
theorem put_single (l : I) (a b : Fin 3) :
    put l (single a b 1) = (E l (inc a) (inc b) - E l 3 (inc b)) -
      (E l (inc a) 3 - E l 3 3) := by
  rw [put, single_eq_single_vecMulVec_single, mul_vecMulVec, vecMulVec_mul, vecMul_transpose,
      mulVec_single_one, mulVec_single_one]
  change vecMulVec (Pi.single (l,inc a) 1 - Pi.single (l,3) 1 : Long I)
    (Pi.single (l,inc b) 1 - Pi.single (l,3) 1 : Long I) = _
  simp only [vecMulVec_sub, sub_vecMulVec, E, single_eq_single_vecMulVec_single]

omit [Fintype I] in
theorem put_induction (l : I) (A : Mat) (Q : Big I → Prop)
    (zero : Q 0) (add : ∀ X Y, Q X → Q Y → Q (X+Y))
    (sub : ∀ X Y, Q X → Q Y → Q (X-Y))
    (h : ∀ a b, Q (E l a b - E l 3 b)) : Q (put l A) := by
  induction A using Matrix.induction_on with
  | h_add X Y hx hy =>
    rw [show put l (X+Y) = put l X + put l Y by
      simp only [put, Matrix.mul_add, Matrix.add_mul]]
    exact add _ _ hx hy
  | h_std_basis i j x =>
    rcases (show ∀ v : F, v = 0 ∨ v = 1 by decide) x with rfl | rfl
    · simpa [put] using zero
    · rw [put_single]
      exact sub _ _ (h _ _) (h _ _)

omit [Fintype I] in
theorem put_induction' (l : I) (A : Mat) (Q : Big I → Prop)
    (zero : Q 0) (add : ∀ X Y, Q X → Q Y → Q (X+Y))
    (sub : ∀ X Y, Q X → Q Y → Q (X-Y))
    (h : ∀ a b, Q (E l a b)) : Q (put l A) :=
  put_induction l A Q zero add sub (fun a b => sub _ _ (h a b) (h 3 b))

/-- Each equality moves one index inside a block disjoint from the other two. -/
structure Stable : Prop where
  row : ∀ l r : I, l ≠ r → ∀ a b c d i j,
    T (E l a b) (E l c d) (r,i) j = T (E l a b) (E l c d) (r,4) j
  col : ∀ l s : I, l ≠ s → ∀ a b c d i j,
    T (E l a b) (E l c d) i (s,j) = T (E l a b) (E l c d) i (s,4)
  input : ∀ l m : I, l ≠ m → ∀ i : Idx I, l ≠ i.1 → ∀ a b c d j,
    T (E l a b) (E m c d) i j = T (E l 3 b) (E m c d) i j

omit [Fintype I] in
theorem equal_entries (l : I) (A B : Mat) (i j k n : Idx I)
    (h : ∀ a b c d, T (E l a b) (E l c d) i j = T (E l a b) (E l c d) k n) :
    T (put l A) (put l B) i j = T (put l A) (put l B) k n := by
  apply put_induction' l A (fun X => T X (put l B) i j = T X (put l B) k n)
  · simp
  · intro X Y hx hy; simp only [map_add, LinearMap.add_apply, Matrix.add_apply, hx, hy]
  · intro X Y hx hy; simp only [map_sub, LinearMap.sub_apply, Matrix.sub_apply, hx, hy]
  intro a b
  apply put_induction' l B (fun Y => T (E l a b) Y i j = T (E l a b) Y k n)
  · simp
  · intro X Y hx hy; simp only [map_add, Matrix.add_apply, hx, hy]
  · intro X Y hx hy; simp only [map_sub, Matrix.sub_apply, hx, hy]
  exact h a b

omit [Fintype I] in
theorem outside (h : Stable T) (l m : I) (hl : l ≠ m) (A B : Mat)
    (i j : Idx I) (hi : l ≠ i.1) : T (put l A) (put m B) i j = 0 := by
  apply put_induction l A (fun X => T X (put m B) i j = 0)
  · simp
  · intro X Y hx hy; simp only [map_add, LinearMap.add_apply, Matrix.add_apply, hx, hy, add_zero]
  · intro X Y hx hy; simp only [map_sub, LinearMap.sub_apply, Matrix.sub_apply, hx, hy, sub_zero]
  intro a b
  apply put_induction' m B (fun Y => T (E l a b - E l 3 b) Y i j = 0)
  · simp
  · intro X Y hx hy; rw [map_add, Matrix.add_apply, hx, hy, add_zero]
  · intro X Y hx hy; rw [map_sub, Matrix.sub_apply, hx, hy, sub_zero]
  intro c d
  rw [map_sub, LinearMap.sub_apply, Matrix.sub_apply, h.input l m hl i hi a b c d j, sub_self]

omit [Fintype I] in
theorem cross_zero (h : Stable T) (hs : ∀ A B, T A B = T B A)
    (l m : I) (hl : l ≠ m) (A B : Mat) : T (put l A) (put m B) = 0 := by
  ext i j
  by_cases hi : l = i.1
  · rw [hs]
    exact outside T h m l hl.symm B A i j (by rw [← hi]; exact hl.symm)
  exact outside T h l m hl A B i j hi

theorem left_out (h : Stable T) (l r : I) (hl : l ≠ r) (A B : Mat) :
    (D r)ᵀ * T (put l A) (put l B) = 0 := by
  ext i j
  change (Pi.single (r,inc i) 1 - Pi.single (r,4) 1 : Long I) ⬝ᵥ
    (T (put l A) (put l B)).col j = 0
  rw [sub_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul, sub_eq_zero]
  exact equal_entries T l A B _ _ _ _ (fun a b c d => h.row l r hl a b c d (inc i) j)

theorem right_out (h : Stable T) (l r : I) (hl : l ≠ r) (A B : Mat) :
    T (put l A) (put l B) * D r = 0 := by
  ext i j
  change (T (put l A) (put l B)).row i ⬝ᵥ
    (Pi.single (r,inc j) 1 - Pi.single (r,4) 1 : Long I) = 0
  rw [dotProduct_sub, dotProduct_single, dotProduct_single, mul_one, mul_one, sub_eq_zero]
  exact equal_entries T l A B _ _ _ _ (fun a b c d => h.col l r hl a b c d i (inc j))

def bundle (x : I → Vec) : Long I := ∑ i, D i *ᵥ x i

theorem extract (x : I → Vec) (l : I) : (P l)ᵀ *ᵥ bundle x = x l := by
  rw [bundle, mulVec_sum, Finset.sum_eq_single l]
  · rw [mulVec_mulVec, duality', ite_eq_left rfl, one_mulVec]
  · intro j _ hj
    rw [mulVec_mulVec, duality', ite_eq_right (Ne.symm hj), zero_mulVec]
  · simp

theorem recover (h : Stable T) (l : I) (A B : Mat) (x y : I → Vec) :
    bundle x ⬝ᵥ (T (put l A) (put l B) *ᵥ bundle y) =
      x l ⬝ᵥ (localOp T l A B *ᵥ y l) := by
  let M := T (put l A) (put l B)
  have he : M *ᵥ bundle y = (M * D l) *ᵥ y l := by
    rw [bundle, mulVec_sum, Finset.sum_eq_single l]
    · rw [mulVec_mulVec]
    · intro r _ hr
      rw [mulVec_mulVec, right_out T h l r (Ne.symm hr), zero_mulVec]
    · simp
  change bundle x ⬝ᵥ (M *ᵥ bundle y) = x l ⬝ᵥ (((D l)ᵀ * M * D l) *ᵥ y l)
  rw [he, dotProduct_mulVec, bundle, sum_vecMul, Finset.sum_eq_single l]
  · rw [vecMul_mulVec, ← Matrix.mul_assoc, dotProduct_mulVec]
  · intro r _ hr
    rw [vecMul_mulVec, ← Matrix.mul_assoc, left_out T h l r (Ne.symm hr),
      Matrix.zero_mul, vecMul_zero]
  · simp

theorem control (x y : I → Vec) (l : I) (A : Mat)
    (hx : x l ᵥ* A = 0) (hy : A *ᵥ y l = 0) :
    bundle x ᵥ* put l A = 0 ∧ put l A *ᵥ bundle y = 0 := by
  have he : bundle x ᵥ* P l = x l := by
    simpa only [vecMul_transpose, transpose_transpose] using
      (vecMul_transpose (P l)ᵀ (bundle x)).trans (extract x l)
  constructor
  · rw [put, ← vecMul_vecMul, ← vecMul_vecMul, he, hx, zero_vecMul]
  · rw [put, ← mulVec_mulVec, extract, ← mulVec_mulVec, hy, mulVec_zero]

/-- Construct the identity submatrix on the restricted space. -/
theorem amplify (h : Stable T) (hs : ∀ A B, T A B = T B A) (hd : ∀ A, T A A = A) :
    ∃ (x y : Long I) (A B : I → Big I),
      (∀ l, x ᵥ* A l = 0 ∧ A l *ᵥ y = 0) ∧ (∀ l, x ᵥ* B l = 0 ∧ B l *ᵥ y = 0) ∧
        ∀ l m, x ⬝ᵥ (T (A l) (B m) *ᵥ y) = if l = m then 1 else 0 := by
  have sym (l : I) (A B : Mat) : localOp T l A B = localOp T l B A := by
    change (D l)ᵀ * T (put l A) (put l B) * D l = _
    rw [hs]; rfl
  choose x y A B hA hB hA' hB' hp using fun l => matrix_obstruction (localOp T l)
    (sym l) (local_diag T hd l)
  refine ⟨bundle x, bundle y, fun l => put l (A l), fun l => put l (B l),
    fun l => control x y l _ (hA l) (hA' l), fun l => control x y l _ (hB l) (hB' l), ?_⟩
  intro l m
  by_cases he : l = m
  · subst m
    rw [recover T h, hp, ite_eq_left rfl]
  · rw [cross_zero T h hs l m he, zero_mulVec, dotProduct_zero, ite_eq_right he]

def controls (x y : Long I) : Submodule F (Big I) where
  carrier := {A | x ᵥ* A = 0 ∧ A *ᵥ y = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro A B ⟨ha,hb⟩ ⟨hc,hd⟩
    exact ⟨by rw [vecMul_add, ha, hc, add_zero], by rw [add_mulVec, hb, hd, add_zero]⟩
  smul_mem' := by
    rintro c A ⟨ha,hb⟩
    exact ⟨by rw [vecMul_smul, ha, smul_zero], by rw [smul_mulVec, hb, smul_zero]⟩

def restricted (x y : Long I) :
    controls x y →ₗ[F] controls x y →ₗ[F] F :=
  LinearMap.mk₂ F (fun A B => x ⬝ᵥ (T A B *ᵥ y))
    (by intros; simp only [Submodule.coe_add, map_add, LinearMap.add_apply, add_mulVec, dotProduct_add])
    (by intros; simp only [Submodule.coe_smul_of_tower, map_smul, LinearMap.smul_apply,
      smul_mulVec, dotProduct_smul])
    (by intros; simp only [Submodule.coe_add, map_add, add_mulVec, dotProduct_add])
    (by intros; simp only [Submodule.coe_smul_of_tower, map_smul, smul_mulVec, dotProduct_smul])

theorem rank_of_tests {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] (f : X →ₗ[K] X →ₗ[K] K)
    (a b : I → X) (h : ∀ i j, f (a i) (b j) = if i = j then 1 else 0) :
    Fintype.card I ≤ Module.finrank K (LinearMap.range f) := by
  let v : I → LinearMap.range f := fun i => f.rangeRestrict (a i)
  have he (i j : I) : (v i).val (b j) = if i = j then 1 else 0 := h i j
  have hi : LinearIndependent K v := by
    refine (Fintype.linearIndependent_iff (R := K) (v := v)).mpr ?_
    intro g hg j
    have hc := congrArg (fun z : LinearMap.range f => z.val (b j)) hg
    simpa [Submodule.coe_sum, LinearMap.sum_apply, he] using hc
  exact hi.fintype_card_le_finrank

theorem block_rank (h : Stable T) (hs : ∀ A B, T A B = T B A) (hd : ∀ A, T A A = A) :
    ∃ x y : Long I, Fintype.card I ≤ Module.finrank F (LinearMap.range (restricted T x y)) := by
  obtain ⟨x, y, A, B, hA, hB, hh⟩ := amplify T h hs hd
  exact ⟨x, y, rank_of_tests (restricted T x y)
    (fun i => ⟨A i, hA i⟩) (fun i => ⟨B i, hB i⟩) hh⟩

end Nilsson.Obstruction
