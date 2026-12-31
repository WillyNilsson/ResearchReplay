import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# RanksAdjustment

Combinatorial model of Sections 1 and 8 (compact-sign realization).

Encoding:
* The field is a `Bool`: `true` is `s = 7` (`N = 14`, `R = (1,9,11)`) and
  `false` is `s = 9` (`N = 9`, `R = (1,4,7)`).
* The places are `Fin 3`: `0` is label `1`, `1` is "second" and `2` is "third".
* A weight-one `F`-Hodge structure is recorded as `(rank, hol)`. Here `hol p` is the
  holomorphic dimension at the embedding `R p`. The conjugate embeddings carry the
  complements.
* The Hodge numbers of `(U ⊗_F V ⊗_F X)(1)` at a place are computed by the standard
  convolution rule for Hodge types of a tensor product. The type `(1,0)` part is the
  weight-3 type `(2,1)` part, namely `t21`.

This convolution rule is classical background. It is built into `tensorTwist` and is
not derived from Hodge theory here. All statements are exact dimension and character
computations in this model.
-/

namespace RanksAdjustment

/-- Weight-one `F`-Hodge data: `(F-rank, holomorphic dimensions at the places)`. -/
abbrev HS := ℕ × (Fin 3 → ℕ)

/-- A function on the three places `1`, second, third. -/
def tri (a b c : ℕ) (p : Fin 3) : ℕ :=
  if p.val = 0 then a else if p.val = 1 then b else c

theorem tri_zero (a b c : ℕ) : tri a b c 0 = a := rfl
theorem tri_one (a b c : ℕ) : tri a b c 1 = b := rfl
theorem tri_two (a b c : ℕ) : tri a b c 2 = c := rfl

theorem fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ p, P p := by
  intro p
  match p with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨n + 3, h⟩ => exact absurd h (by omega)

theorem hs_ext {U V : HS} (h1 : U.1 = V.1) (h2 : ∀ p, U.2 p = V.2 p) : U = V :=
  Prod.ext h1 (funext h2)

/-- `N = 14` for `s = 7`, `N = 9` for `s = 9`. -/
def N : Bool → ℕ
  | true => 14
  | false => 9

/-- The order-three subgroup `R` of `(ℤ/N)^×`, in order. -/
def R : Bool → Fin 3 → ℕ
  | true => tri 1 9 11
  | false => tri 1 4 7

/-- Decode a residue into a label. -/
def placeOf (f : Bool) (n : ℕ) : Fin 3 :=
  if n = R f 1 then 1 else if n = R f 2 then 2 else 0

theorem R_closed (f : Bool) (p q : Fin 3) :
    R f (placeOf f (R f p * R f q % N f)) = R f p * R f q % N f := by
  revert p q
  cases f <;> decide

theorem R_cube (f : Bool) (p : Fin 3) : (R f p) ^ 3 % N f = 1 := by
  revert p
  cases f <;> decide

def valid (V : HS) : Prop := ∀ p, V.2 p ≤ V.1

def anti (V : HS) (p : Fin 3) : ℕ := V.1 - V.2 p

def t30 (U V X : HS) (p : Fin 3) : ℕ := U.2 p * V.2 p * X.2 p

def t21 (U V X : HS) (p : Fin 3) : ℕ :=
  U.2 p * V.2 p * anti X p + U.2 p * anti V p * X.2 p + anti U p * V.2 p * X.2 p

def t12 (U V X : HS) (p : Fin 3) : ℕ :=
  U.2 p * anti V p * anti X p + anti U p * V.2 p * anti X p
    + anti U p * anti V p * X.2 p

def t03 (U V X : HS) (p : Fin 3) : ℕ := anti U p * anti V p * anti X p

/-- `(U ⊗_F V ⊗_F X)(1)`: rank and holomorphic (type `(1,0)`) dimensions. -/
def tensorTwist (U V X : HS) : HS := (U.1 * V.1 * X.1, fun p => t21 U V X p)

/-- Absence of the types `(3,0)` and `(0,3)` before the twist. -/
def NoExtreme (U V X : HS) : Prop := ∀ p, t30 U V X p = 0 ∧ t03 U V X p = 0

def oplus (U V : HS) : HS := (U.1 + V.1, fun p => U.2 p + V.2 p)

/-- Complex conjugation of all labels. -/
def conj (V : HS) : HS := (V.1, fun p => V.1 - V.2 p)

/-- Exact dimension count: the four weight-3 types fill the tensor product. -/
theorem dim_sum (U V X : HS) (p : Fin 3) (hU : U.2 p ≤ U.1)
    (hV : V.2 p ≤ V.1) (hX : X.2 p ≤ X.1) :
    t30 U V X p + t21 U V X p + t12 U V X p + t03 U V X p = U.1 * V.1 * X.1 := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hU
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hV
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hX
  simp only [t30, t21, t12, t03, anti, ha, hb, hc, Nat.add_sub_cancel_left]
  ring

/-- The conjugate of a pure tensor is computed by `t12`. -/
theorem conj_tensor_hol (U V X : HS) (p : Fin 3) (hU : U.2 p ≤ U.1)
    (hV : V.2 p ≤ V.1) (hX : X.2 p ≤ X.1)
    (h30 : t30 U V X p = 0) (h03 : t03 U V X p = 0) :
    (conj (tensorTwist U V X)).2 p = t12 U V X p := by
  have hd := dim_sum U V X p hU hV hX
  show U.1 * V.1 * X.1 - t21 U V X p = t12 U V X p
  rw [h30, h03] at hd
  omega

theorem conj_conj (V : HS) (hV : valid V) : conj (conj V) = V := by
  refine hs_ext rfl ?_
  intro p
  show V.1 - (V.1 - V.2 p) = V.2 p
  have := hV p
  omega

/-! ## The data of Section 1 -/

def Wh : Bool → ℕ → Fin 3 → ℕ
  | true, r => tri 1 0 r
  | false, r => tri 1 r 0

/-- The standard object `W_r`. -/
def Wst (f : Bool) (r : ℕ) : HS := (r, Wh f r)

def Bh : Bool → Fin 3 → ℕ
  | true => tri 0 2 1
  | false => tri 0 1 2

/-- The `F`-plane `B`. -/
def Bpl (f : Bool) : HS := (2, Bh f)

def Ch : Bool → Bool → Fin 3 → ℕ
  | true, e => tri 1 e.toNat 0
  | false, e => tri 1 0 e.toNat

/-- The `F`-line `C_ε`. -/
def Cln (f : Bool) (ε : Bool) : HS := (1, Ch f ε)

/-- The final column of the table. -/
def Th : Bool → ℕ → Bool → Fin 3 → ℕ
  | true, r, e => tri 2 (2 * r * e.toNat) r
  | false, r, e => tri 2 r (2 * r * e.toNat)

theorem Wst_valid (f : Bool) (r : ℕ) (hr : 1 ≤ r) : valid (Wst f r) := by
  unfold valid
  refine fin3 ?_ ?_ ?_ <;> cases f <;>
    simp [Wst, Wh, tri_zero, tri_one, tri_two] <;> omega

-- Scope: the table of Section 1 for arbitrary rank `r`, both fields, `ε = 0,1`.
theorem tableB (f : Bool) (r : ℕ) (ε : Bool) :
    tensorTwist (Wst f r) (Bpl f) (Cln f ε) = (2 * r, Th f r ε) := by
  refine hs_ext ?_ (fin3 ?_ ?_ ?_)
  · show r * 2 * 1 = 2 * r
    omega
  all_goals
    cases f <;> cases ε <;>
      simp [tensorTwist, t21, anti, Wst, Bpl, Cln, Wh, Bh, Ch, Th,
        tri_zero, tri_one, tri_two] <;> omega

theorem tableB_noExtreme (f : Bool) (r : ℕ) (ε : Bool) :
    NoExtreme (Wst f r) (Bpl f) (Cln f ε) := by
  unfold NoExtreme
  refine fin3 ?_ ?_ ?_ <;> cases f <;> cases ε <;>
    simp [t30, t03, anti, Wst, Bpl, Cln, Wh, Bh, Ch, tri_zero, tri_one, tri_two]

/-! ## Passage `r = 2` to `r = 3` via a line -/

def Eh : Bool → Fin 3 → ℕ
  | true => tri 0 0 1
  | false => tri 0 1 0

def Eln (f : Bool) : HS := (1, Eh f)

-- Scope: adding the line `(0,0,1)` resp. `(0,1,0)` to `W_2` gives the signature of `W_3`.
theorem passage (f : Bool) : oplus (Wst f 2) (Eln f) = Wst f 3 := by
  refine hs_ext rfl (fin3 ?_ ?_ ?_) <;> cases f <;>
    simp [oplus, Wst, Eln, Wh, Eh, tri_zero, tri_one, tri_two]

/-! ## Section 8: the summands `L ⊂ B` -/

def Lh : Bool → Bool → Fin 3 → ℕ
  | true, l => tri 0 1 l.toNat
  | false, l => tri 0 l.toNat 1

/-- The summand `L` of `B`. Its type at the indefinite place of `B` is `ℓ`. -/
def Lln (f : Bool) (ℓ : Bool) : HS := (1, Lh f ℓ)

/-- `B = L ⊕ L'`. Either summand may be chosen. -/
theorem split_B (f : Bool) (ℓ : Bool) : oplus (Lln f ℓ) (Lln f (!ℓ)) = Bpl f := by
  refine hs_ext rfl (fin3 ?_ ?_ ?_) <;> cases f <;> cases ℓ <;>
    simp [oplus, Lln, Lh, Bpl, Bh, tri_zero, tri_one, tri_two]

/-- The place of indefiniteness of `B`, and the remaining compact place. -/
def indefB : Bool → Fin 3
  | true => 2
  | false => 1

def remB : Bool → Fin 3
  | true => 1
  | false => 2

/-- Opposite cancellation at place one: the auxiliary `L` and `C` have opposite types. -/
theorem cancel_one (f : Bool) (ℓ ε : Bool) :
    (Lln f ℓ).2 0 = 0 ∧ (Cln f ε).2 0 = 1 := by
  cases f <;> simp [Lln, Lh, Cln, Ch, tri_zero]

/-- Opposite cancellation at the indefinite place of `B`: `W` and `C` have opposite
scalar types. -/
theorem cancel_indefB (f : Bool) (r : ℕ) (ε : Bool) :
    (Wst f r).2 (indefB f) = r ∧ (Cln f ε).2 (indefB f) = 0 := by
  cases f <;> simp [Wst, Wh, Cln, Ch, indefB, tri_one, tri_two]

/-- The remaining place: `W` and `L` are fixed, and `C` carries `ε`. -/
theorem remaining_place (f : Bool) (r : ℕ) (ℓ ε : Bool) :
    (Wst f r).2 (remB f) = 0 ∧ (Lln f ℓ).2 (remB f) = 1
      ∧ (Cln f ε).2 (remB f) = ε.toNat := by
  cases f <;> simp [Wst, Wh, Lln, Lh, Cln, Ch, remB, tri_one, tri_two]

def LT : Bool → ℕ → Bool → Bool → Fin 3 → ℕ
  | true, r, l, e => tri 1 (r * e.toNat) (r * l.toNat)
  | false, r, l, e => tri 1 (r * l.toNat) (r * e.toNat)

theorem lineTable (f : Bool) (r : ℕ) (ℓ ε : Bool) :
    tensorTwist (Wst f r) (Lln f ℓ) (Cln f ε) = (r, LT f r ℓ ε) := by
  refine hs_ext ?_ (fin3 ?_ ?_ ?_)
  · show r * 1 * 1 = r
    omega
  all_goals
    cases f <;> cases ℓ <;> cases ε <;>
      simp [tensorTwist, t21, anti, Wst, Lln, Cln, Wh, Lh, Ch, LT,
        tri_zero, tri_one, tri_two] <;> omega

theorem lineNoExt (f : Bool) (r : ℕ) (ℓ ε : Bool) :
    NoExtreme (Wst f r) (Lln f ℓ) (Cln f ε) := by
  unfold NoExtreme
  refine fin3 ?_ ?_ ?_ <;> cases f <;> cases ℓ <;> cases ε <;>
    simp [t30, t03, anti, Wst, Lln, Cln, Wh, Lh, Ch, tri_zero, tri_one, tri_two]

theorem signBool {x r : ℕ} (h : x = 0 ∨ x = r) : ∃ b : Bool, r * b.toNat = x := by
  rcases h with h | h
  · exact ⟨false, by simp [h]⟩
  · exact ⟨true, by simp [h]⟩

-- Scope: Section 8 for both fields and any rank `r`. Every target with holomorphic
-- dimension 1 at place one and arbitrary compact scalar types is realized as
-- `(W_r ⊗ L ⊗ C_ε)(1)` with `L` a summand of `B` (split summand unchanged), and the
-- tensor is pure (no types `(3,0)`, `(0,3)`).
theorem compact_sign_realization (f : Bool) (r : ℕ) (V : HS) (hr : V.1 = r)
    (h1 : V.2 0 = 1) (hc : ∀ p : Fin 3, p ≠ 0 → V.2 p = 0 ∨ V.2 p = r) :
    ∃ ℓ ε : Bool, oplus (Lln f ℓ) (Lln f (!ℓ)) = Bpl f
      ∧ tensorTwist (Wst f r) (Lln f ℓ) (Cln f ε) = V
      ∧ NoExtreme (Wst f r) (Lln f ℓ) (Cln f ε) := by
  cases f with
  | true =>
    obtain ⟨e, he⟩ := signBool (hc 1 (by decide))
    obtain ⟨l, hl⟩ := signBool (hc 2 (by decide))
    refine ⟨l, e, split_B _ _, ?_, lineNoExt _ _ _ _⟩
    rw [lineTable]
    refine hs_ext hr.symm (fin3 ?_ ?_ ?_)
    · exact h1.symm
    · exact he
    · exact hl
  | false =>
    obtain ⟨l, hl⟩ := signBool (hc 1 (by decide))
    obtain ⟨e, he⟩ := signBool (hc 2 (by decide))
    refine ⟨l, e, split_B _ _, ?_, lineNoExt _ _ _ _⟩
    rw [lineTable]
    refine hs_ext hr.symm (fin3 ?_ ?_ ?_)
    · exact h1.symm
    · exact hl
    · exact he

-- Scope: the conjugate orientation (all labels conjugated, so the holomorphic
-- dimension at place one is `r - 1`). It is realized as the conjugate of the tensor.
theorem compact_sign_realization_conj (f : Bool) (r : ℕ) (V : HS) (hV : valid V)
    (hr : V.1 = r) (hr1 : 1 ≤ r) (h1 : V.2 0 = r - 1)
    (hc : ∀ p : Fin 3, p ≠ 0 → V.2 p = 0 ∨ V.2 p = r) :
    ∃ ℓ ε : Bool, oplus (Lln f ℓ) (Lln f (!ℓ)) = Bpl f
      ∧ conj (tensorTwist (Wst f r) (Lln f ℓ) (Cln f ε)) = V := by
  have k0 : (conj V).1 = r := hr
  have k1 : (conj V).2 0 = 1 := by
    show V.1 - V.2 0 = 1
    omega
  have kc : ∀ p : Fin 3, p ≠ 0 → (conj V).2 p = 0 ∨ (conj V).2 p = r := by
    intro p hp
    show V.1 - V.2 p = 0 ∨ V.1 - V.2 p = r
    rcases hc p hp with h | h <;> omega
  obtain ⟨ℓ, ε, hs, hT, -⟩ := compact_sign_realization f r (conj V) k0 k1 kc
  exact ⟨ℓ, ε, hs, by rw [hT, conj_conj V hV]⟩

/-! ## Reindexing `B` by its indefinite row -/

/-- Relabel by multiplication by `u`. -/
def reindex (f : Bool) (u : ℕ) (V : HS) : HS :=
  (V.1, fun p => V.2 (placeOf f (R f p * u % N f)))

-- Scope: multiplying by the index of the indefinite place of `B` turns `B` into the
-- standard rank-two object, for both fields.
theorem reindex_B (f : Bool) : reindex f (R f (indefB f)) (Bpl f) = Wst f 2 := by
  refine hs_ext rfl ?_
  cases f <;> decide

end RanksAdjustment

#print axioms RanksAdjustment.tableB
#print axioms RanksAdjustment.tableB_noExtreme
#print axioms RanksAdjustment.passage
#print axioms RanksAdjustment.compact_sign_realization
#print axioms RanksAdjustment.compact_sign_realization_conj
#print axioms RanksAdjustment.reindex_B
