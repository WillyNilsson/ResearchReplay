import Wheel.Sets

namespace Wheel
open Metric

variable {S : Set Pt}

/-- Every finite set of positive diameter has a k-fold Borsuk cover. -/
theorem finite_borsuk (hS : S.Finite) (hd : 0<diam S) (k : ℕ) :
    BorsukCover S (borsuk S k) k := by
  letI : Fintype S := hS.fintype
  have H := ((scaled hS hd).ordinary).repeat k
  rw [one_mul] at H
  exact Nat.sInf_mem (s := {m | BorsukCover S m k}) ⟨4*k,(borsukCover_iff hS hd).2 H⟩

theorem finite_fractional (hS : S.Finite) (hd : 0<diam S) :
    fracBorsuk S = Fractional (scaled hS hd).E := by
  letI : Fintype S := hS.fintype
  apply le_antisymm
  · apply le_csInf
    · exact ⟨_,4,1,by decide,(scaled hS hd).ordinary,rfl⟩
    · rintro q ⟨m,k,hk,H,rfl⟩
      have hmk : borsuk S k ≤ m := Nat.sInf_le (s := {n | BorsukCover S n k})
        ((borsukCover_iff hS hd).2 H)
      apply le_trans (b := (borsuk S k:ℝ)/k)
      · apply csInf_le _ (show (borsuk S k:ℝ)/k ∈ {r : ℝ | ∃ l : ℕ, 0<l ∧ r=(borsuk S l:ℝ)/l}
          from ⟨k,hk,rfl⟩)
        refine ⟨0,?_⟩
        rintro q ⟨l,hl,rfl⟩
        positivity
      · exact div_le_div_of_nonneg_right (by exact_mod_cast hmk) (by positivity)
  · apply le_csInf
    · exact ⟨_,1,by decide,rfl⟩
    · rintro q ⟨k,hk,rfl⟩
      exact ((borsukCover_iff hS hd).1 (finite_borsuk hS hd k)).upper hk

/-- Hujter and Lángi, Problem 1, with the converse. -/
theorem fractional_iff_tetrahedron (hS : S.Finite) (hd : 0<diam S) :
    fracBorsuk S = 4 ↔ HasTetrahedron S := by
  letI : Fintype S := hS.fintype
  rw [finite_fractional hS hd, (scaled hS hd).fractional_eq, scaled_tet]

/-- Sharp denominator-two test. -/
theorem double_iff_no_tetrahedron (hS : S.Finite) (hd : 0<diam S) :
    BorsukCover S 7 2 ↔ ¬HasTetrahedron S := by
  letI : Fintype S := hS.fintype
  rw [borsukCover_iff hS hd, (scaled hS hd).double_iff, scaled_tet]

theorem fractional_without_tetrahedron (hS : S.Finite) (hd : 0<diam S)
    (ht : ¬ HasTetrahedron S) : fracBorsuk S ≤ 7/2 := by
  letI : Fintype S := hS.fintype
  rw [finite_fractional hS hd]
  exact (scaled hS hd).fractional_bound (mt (scaled_tet hS hd).mp ht)

theorem multiple_without_tetrahedron (hS : S.Finite) (hd : 0<diam S)
    (ht : ¬ HasTetrahedron S) (k : ℕ) : borsuk S k ≤ (7*k+1)/2 := by
  letI : Fintype S := hS.fintype
  exact Nat.sInf_le (s := {n | BorsukCover S n k}) ((borsukCover_iff hS hd).2
    ((scaled hS hd).multiple (mt (scaled_tet hS hd).mp ht) k))

theorem multiple_without_triangle (hS : S.Finite) (hd : 0<diam S)
    (ht : ¬ HasTriangle S) (k : ℕ) : borsuk S k ≤ (19*k+5)/6 := by
  letI : Fintype S := hS.fintype
  have h : ¬Nonempty (Tri (scaled hS hd)) := by
    rintro ⟨T⟩
    exact ht ⟨T.t 0,(T.t 0).property,T.t 1,(T.t 1).property,T.t 2,(T.t 2).property,
      (scaled_edge hS hd _ _).1 (T.complete (by decide : (0:Fin 3)≠1)),
      (scaled_edge hS hd _ _).1 (T.complete (by decide : (1:Fin 3)≠2)),
      (scaled_edge hS hd _ _).1 (T.complete (by decide : (2:Fin 3)≠0))⟩
  exact Nat.sInf_le (s := {n | BorsukCover S n k}) ((borsukCover_iff hS hd).2
    ((scaled hS hd).triangle_free h k))

theorem multiple_with_tetrahedron (hS : S.Finite) (hd : 0<diam S)
    (ht : HasTetrahedron S) (k : ℕ) : borsuk S k = 4*k := by
  letI : Fintype S := hS.fintype
  apply le_antisymm
  · have H := (scaled hS hd).ordinary.repeat k
    rw [one_mul] at H
    exact Nat.sInf_le (s := {n | BorsukCover S n k}) ((borsukCover_iff hS hd).2 H)
  · exact ((scaled_tet hS hd).2 ht).bound ((borsukCover_iff hS hd).1 (finite_borsuk hS hd k))

end Wheel

