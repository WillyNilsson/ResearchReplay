import Wheel.Reduction
import Wheel.TriCover

namespace Wheel
open Finset
variable {V : Type*} {m k : ℕ}

noncomputable def Fractional (E : V → V → Prop) : ℝ :=
  sInf {q : ℝ | ∃ m k : ℕ, 0<k ∧ Cover E m k ∧ q=(m:ℝ)/k}

theorem Cover.upper {E : V → V → Prop} (h : Cover E m k) (hk : 0<k) :
    Fractional E ≤ (m:ℝ)/k := by
  apply csInf_le _ (show (m:ℝ)/k ∈ {q : ℝ | ∃ m k : ℕ, 0<k ∧ Cover E m k ∧ q=(m:ℝ)/k}
    from ⟨m,k,hk,h,rfl⟩)
  refine ⟨0,?_⟩
  rintro q ⟨n,l,hl,_,rfl⟩
  positivity

theorem Tet.bound {E : V → V → Prop} (ht : Tet E) (h : Cover E m k) : 4*k ≤ m := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd⟩ := ht
  obtain ⟨L,hL,hD⟩ := h
  have H := card_le_univ (L a ∪ L b ∪ L c ∪ L d)
  rw [card_union_of_disjoint (disjoint_union_left.mpr
      ⟨disjoint_union_left.mpr ⟨hD had,hD hbd⟩,hD hcd⟩),
    card_union_of_disjoint (disjoint_union_left.mpr ⟨hD hac,hD hbc⟩),
    card_union_of_disjoint (hD hab),Fintype.card_fin] at H
  have ha := hL a
  have hb := hL b
  have hc := hL c
  have hd := hL d
  omega

namespace Config
variable [Fintype V] (C : Config V)

theorem ordinary : Cover C.E 4 1 := by
  by_cases ht : Nonempty (Tri C)
  · exact ht.some.single
  · exact C.triangle_free ht 1

/-- Sharp uniform double cover when the full-diameter tetrahedron is absent. -/
theorem double (h : ¬Tet C.E) : Cover C.E 7 2 := by
  by_cases ht : Nonempty (Tri C)
  · exact ht.some.double h
  · exact C.triangle_free ht 2

theorem multiple (h : ¬Tet C.E) (k : ℕ) : Cover C.E ((7*k+1)/2) k := by
  have H := (C.double h).repeat (k/2)
  by_cases hk : k%2=0
  · rwa [show 7*(k/2)=(7*k+1)/2 by omega, show 2*(k/2)=k by omega] at H
  · have H' := H.add C.ordinary
    rwa [show 7*(k/2)+4=(7*k+1)/2 by omega, show 2*(k/2)+1=k by omega] at H'

theorem fractional_bound (h : ¬Tet C.E) : Fractional C.E ≤ 7/2 := by
  have H := (C.double h).upper (by decide)
  norm_num at H
  exact H

theorem fractional_eq : Fractional C.E = 4 ↔ Tet C.E := by
  constructor
  · intro eq
    by_contra ht
    linarith [C.fractional_bound ht]
  · intro ht
    apply le_antisymm
    · simpa using C.ordinary.upper (by decide)
    · apply le_csInf
      · exact ⟨_,4,1,by decide,C.ordinary,rfl⟩
      · rintro q ⟨n,l,hl,H,rfl⟩
        apply (le_div_iff₀ (by positivity : 0<(l:ℝ))).2
        exact_mod_cast ht.bound H

theorem double_iff : Cover C.E 7 2 ↔ ¬Tet C.E := by
  refine ⟨fun h ht => ?_, C.double⟩
  have H := ht.bound h
  omega

end Config
end Wheel

