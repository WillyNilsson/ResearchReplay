module

public import Nilsson.AffineHead
import Mathlib.Tactic.Abel

/-!
Sharp obstruction lengths for the affine exterior filtration. Survival
is the filtered-chain criterion in §1 of curves.tex.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine
open Module exteriorPower Letter

variable {m : ℕ}

def higher (m : ℕ) : Submodule ℚ (Chain m) where
  carrier := {A | (∀ i, A.1 i ∈ filtration m 1) ∧ (∀ i, A.2 i ∈ filtration m 1)}
  zero_mem' := ⟨fun _ => (filtration _ _).zero_mem, fun _ => (filtration _ _).zero_mem⟩
  add_mem' := fun {_ _} hA hB =>
    ⟨fun i => (filtration _ _).add_mem (hA.1 i) (hB.1 i),
     fun i => (filtration _ _).add_mem (hA.2 i) (hB.2 i)⟩
  smul_mem' := fun c _ hA =>
    ⟨fun i => (filtration _ _).smul_mem c (hA.1 i),
     fun i => (filtration _ _).smul_mem c (hA.2 i)⟩

/-- A lift with the specified first quotient and boundary of depth r. -/
def Survives (r : ℕ) (A : Chain m) : Prop :=
  ∃ X ∈ higher m, boundary (A+X) ∈ filtration m r

theorem higher_G (i : Fin m) {x : D m} (hx : x ∈ filtration m 1) : onG i x ∈ higher m := by
  refine ⟨?_,fun _ => (filtration _ _).zero_mem⟩
  intro t
  change (Pi.single i x : Fin m → D m) t ∈ _
  by_cases e : t = i
  · simpa [e]
  · simp [e]

theorem higher_K (i : Fin m) {x : D m} (hx : x ∈ filtration m 1) : onK i x ∈ higher m := by
  refine ⟨fun _ => (filtration _ _).zero_mem,?_⟩
  intro t
  change (Pi.single i x : Fin m → D m) t ∈ _
  by_cases e : t = i
  · simpa [e]
  · simp [e]

namespace Survives

variable {r : ℕ} {A B : Chain m}

theorem zero : Survives r (0 : Chain m) :=
  ⟨0, (higher m).zero_mem, by simp⟩

theorem add (hA : Survives r A) (hB : Survives r B) : Survives r (A+B) := by
  obtain ⟨X,hX,eX⟩ := hA
  obtain ⟨Y,hY,eY⟩ := hB
  refine ⟨X+Y,(higher m).add_mem hX hY,?_⟩
  rw [add_add_add_comm A B, boundary_add]
  exact (filtration _ _).add_mem eX eY

theorem smul (hA : Survives r A) (c : ℚ) : Survives r (c • A) := by
  obtain ⟨X,hX,eX⟩ := hA
  refine ⟨c • X,(higher _).smul_mem c hX,?_⟩
  rw [← smul_add, boundary_smul]
  exact (filtration _ _).smul_mem _ eX

theorem horizontal (hA : Survives r A) (j k : Fin m) (hr : depth j k < r) : J A j k = 0 := by
  obtain ⟨X,hX,eX⟩ := hA
  have he := obstruction (A+X) j k hr eX
  have ht : count (topWord k) ≤ 1 := by rw [← rung_top j,weight_rung]; omega
  simpa only [J, Prod.fst_add, Pi.add_apply, map_add, detect ht (hX.1 j), add_zero] using he

end Survives

/-- The first-quotient chain bearing the single horizontal entry. -/
def single (j k : Fin m) := onG j (term (topWord k))

theorem top_injective (k : Fin m) : Function.Injective (topWord k) := by
  let read : Letter m → Fin (m+2) := fun
    | o => 0
    | f _ => Fin.succ 0
    | h _ => 0
    | u i => slot i
  apply Function.LeftInverse.injective (g := read)
  intro t
  exact Fin.cases rfl (fun i => Fin.cases rfl (fun _ => rfl) i) t

theorem J_single (j k : Fin m) : J (single j k) j k = 1 := by
  simp only [J,single,onG,Pi.single_eq_same]
  exact coeff_self (top_injective k)

theorem J_other (j k i l : Fin m) (hij : i ≠ j) : J (single j k) i l = 0 := by
  simp [J,single,onG,hij]

theorem J_add (A B : Chain m) (j k : Fin m) :
    J (A + B) j k = J A j k + J B j k := by simp [J]

theorem J_smul (c : ℚ) (A : Chain m) (j k : Fin m) :
    J (c • A) j k = c * J A j k := by simp [J]

/-- At every position down to the endpoint, the lifted boundary is
the fixed horizontal wedge plus the current one-vertical monomial. -/
theorem descend (j k : Fin m) (ok : j ≠ k ∨ j.val+1 = m)
    (i : Fin m) (hi : bottom j k ≤ i.val) (hij : i ≤ j) :
    ∃ (X : Chain m) (c : ℚ), X ∈ higher m ∧
      boundary (single j k + X) = term (full (f j) (f k)) + c • term (target i j k) := by
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    by_cases h : i = j
    · subst i
      refine ⟨onK j (term (missing j o (f k) (f j))),1,higher_K j (term_mem ?_),?_⟩
      · simp [missing_count,tangent]
      · rw [one_smul,add_comm (term _) (term _)]
        exact start_horizontal j k ok
    let s : Fin m := ⟨i.val+1,by omega⟩
    have hs : i.val+1 = s.val := rfl
    have hsj : s ≤ j := by omega
    obtain ⟨X,c,hX,eX⟩ := ih s (by omega) (by omega) hsj
    have hik : i ≠ k := by unfold bottom at hi; split at hi <;> omega
    let Y := onG i (term (rung i j k) - term (target s j k))
    have hY : Y ∈ higher m := by
      apply higher_G
      apply (filtration _ _).sub_mem
      · exact term_mem (by rw [weight_rung]; omega)
      · exact term_mem (by rw [weight_target _ _ _ hsj]; omega)
    have eY : boundary Y = term (target i j k) + term (target s j k) := by
      rw [show Y = _ from rfl, boundary_G, interior _ _ _ _ hs hsj hik]
    refine ⟨X - c • Y, -c, (higher _).sub_mem hX ((higher _).smul_mem c hY), ?_⟩
    rw [← add_sub_assoc, boundary_sub, boundary_smul, eX, eY, smul_add]
    have hn : (-c) • term (target i j k) = -(c • term (target i j k)) := neg_smul c (term (target i j k))
    rw [hn]
    abel

theorem string (j k : Fin m) (ok : j ≠ k ∨ j.val+1 = m) (r : ℕ) (hr : r ≤ depth j k) :
    ∃ X ∈ higher m, ∃ d ∈ filtration m r,
      boundary (single j k + X) = term (full (f j) (f k)) + d := by
  let i : Fin m := ⟨bottom j k,lt_of_le_of_lt (bottom_le _ _) j.isLt⟩
  have e : i.val = bottom j k := rfl
  have hij : i ≤ j := bottom_le _ _
  obtain ⟨X,c,hX,h⟩ := descend j k ok i le_rfl hij
  refine ⟨X,hX,_,(filtration _ _).smul_mem c (term_mem ?_),h⟩
  rw [weight_target i j k hij, e]
  unfold depth at hr
  omega

/-- Every nonzero multiple of the final diagonal class survives exactly
through page m. This is the filtered-chain assertion of th:arblate. -/
theorem arbitrary_late (j : Fin m) (hj : j.val+1 = m) (r : ℕ) (c : ℚ) (hc : c ≠ 0) :
    Survives r (c • single j j) ↔ r ≤ m := by
  have he : depth j j = m := by simp [depth,bottom,hj]
  constructor
  · intro h
    by_contra! hr
    have e := h.horizontal j j (by omega)
    rw [J_smul,J_single,mul_one] at e
    contradiction
  · intro hr
    apply Survives.smul
    obtain ⟨X,hX,d,hd,eq⟩ := string j j (Or.inr hj) r (by omega)
    have hz : term (full (f j) (f j)) = 0 :=
      (ιMulti ℚ (m+2) (M := V m)).map_eq_zero_of_eq _
        (i := 0) (j := Fin.succ 0) rfl (Fin.succ_ne_zero _).symm
    exact ⟨X,hX,by rwa [eq,hz,zero_add]⟩

/-- Exact obstruction length of each symmetric off-diagonal entry. -/
theorem pair_survival (j k : Fin m) (hjk : j < k) (r : ℕ) (c : ℚ) (hc : c ≠ 0) :
    Survives r (c • (single j k + single k j)) ↔ r ≤ j.val+1 ∧ j.val+r ≤ k.val := by
  have he : depth j k = j.val+1 := by simp [depth,bottom,hjk.not_gt]
  have hf : depth k j = k.val+1-(j.val+1) := by simp [depth,bottom,hjk]
  constructor
  · intro h
    constructor
    · by_contra! hr
      have e := h.horizontal j k (by omega)
      rw [J_smul,J_add,J_single,J_other _ _ _ _ hjk.ne,add_zero,mul_one] at e
      contradiction
    · by_contra! hr
      have e := h.horizontal k j (by omega)
      rw [J_smul,J_add,J_other _ _ _ _ hjk.ne',J_single,zero_add,mul_one] at e
      contradiction
  · rintro ⟨h1,h2⟩
    apply Survives.smul
    obtain ⟨X,hX,d,hd,eX⟩ := string j k (Or.inl hjk.ne) r (by omega)
    obtain ⟨Y,hY,e,he',eY⟩ := string k j (Or.inl hjk.ne') r (by omega)
    refine ⟨X+Y,(higher _).add_mem hX hY,?_⟩
    rw [add_add_add_comm (single _ _) (single _ _),boundary_add,eX,eY,swap_full (f k) (f j),
      add_add_add_comm (term _) d,add_neg_cancel,zero_add]
    exact (filtration _ _).add_mem hd he'

end Nilsson.Affine
