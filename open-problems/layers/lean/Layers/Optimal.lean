import Layers.Concentration

/-!
Sharpness already holds on a level of diameter one.
-/
noncomputable section
open Set
namespace Layers

def oneRow (w : Word) : Vertex :=
  ⟨[[w.getD 0 0 + 2]], ⟨by
    rintro (_|i) hi
    · simp [row]
    · simp at hi⟩⟩

theorem sharp_Q {C : ℝ} (h : HasQ Vertex C) : 1 ≤ C := by
  have he (x y : Word) (_ : Edge 1 x y) : dist (oneRow x) (oneRow y) ≤ 1 := by
    rw [dist_eq]
    exact_mod_cast gap_same (x := (oneRow x).val) (y := (oneRow y).val) (k := 1) rfl rfl
  obtain ⟨K,hK,hh⟩ := h 1 oneRow 1 (by norm_num) he
  obtain ⟨a,ha,_⟩ := hK.exists_gt 0
  obtain ⟨b,hb,hab⟩ := hK.exists_gt a
  have hxy := hh [a] [b] (by simp [From,Increasing,ha]) (by simp [From,Increasing,hb])
  rw [dist_eq,mul_one] at hxy
  have hn : gap (oneRow [a]).val (oneRow [b]).val ≠ 0 := by
    intro hz
    have hu := (fits_gap _ _).zero hz
    simp [oneRow,hab.ne] at hu
  exact le_trans (by exact_mod_cast Nat.pos_of_ne_zero hn) hxy

end Layers

