import Wheel.Template

namespace Wheel.Template

def core6 : Fin 5 → Finset (Fin 19) :=
  ![{1,4,6,9,11,14}, {0,2,5,7,10,12}, {1,3,6,8,11,13}, {2,4,7,9,12,14}, {0,3,5,8,10,13}]
def off6 : Fin 2 → Fin 11 → Finset (Fin 19) :=
  ![![{5,6,7,8,9,15,16}, {0,5,7,8,15,16}, {1,6,8,9,15,16}, {2,5,7,9,15,16}, {3,5,6,8,15,16}, {4,6,7,9,15,16}, {1,4,6,9,15,16}, {0,2,5,7,15,16}, {1,3,6,8,15,16}, {2,4,7,9,15,16}, {0,3,5,8,15,16}],
    ![{10,11,12,13,14,17,18}, {0,10,12,13,17,18}, {1,11,13,14,17,18}, {2,10,12,14,17,18}, {3,10,11,13,17,18}, {4,11,12,14,17,18}, {1,4,11,14,17,18}, {0,2,10,12,17,18}, {1,3,11,13,17,18}, {2,4,12,14,17,18}, {0,3,10,13,17,18}]]

set_option maxHeartbeats 4000000 in
theorem row6 : Cover Edge 19 6 := by
  have large₁ : ∀ i, 6 ≤ (core6 i).card := by decide +kernel
  have large₂ : ∀ s i, 6 ≤ (off6 s i).card := by decide +kernel
  have safe₁ : ∀ i j, Adj i j → Disjoint (core6 i) (core6 j) := by decide +kernel
  have safe₂ : ∀ i s j, sees j i = true → Disjoint (core6 i) (off6 s j) :=
    by decide +kernel
  have safe₃ : ∀ s t i j, s≠t → Compatible i j → Disjoint (off6 s i) (off6 t j) :=
    by decide +kernel
  refine ⟨Sum.elim core6 (fun x => off6 x.1 x.2), ?_, ?_⟩
  · rintro (i|⟨s,j⟩)
    · exact large₁ i
    · exact large₂ s j
  · rintro (i|⟨s,i⟩) (j|⟨t,j⟩) h
    · exact safe₁ i j h
    · exact safe₂ i t j h
    · exact (safe₂ j s i h).symm
    · exact safe₃ s t i j h.1 h.2

end Wheel.Template
