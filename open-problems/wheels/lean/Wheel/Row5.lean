import Wheel.Template

namespace Wheel.Template

def core5 : Fin 5 → Finset (Fin 16) :=
  ![{6,7,8,13,14}, {0,1,4,9,10}, {6,7,8,11,12}, {9,10,13,14,15}, {0,1,4,11,12}]
def off5 : Fin 2 → Fin 11 → Finset (Fin 16) :=
  ![![{1,2,3,7,15}, {0,1,2,3,15}, {2,3,6,7,15}, {1,2,3,9,15}, {1,2,3,7,11}, {2,3,7,13,15}, {2,3,6,7,13,15}, {0,1,2,3,9,15}, {2,3,6,7,11}, {2,3,9,13,15}, {0,1,2,3,11}],
    ![{4,5,8,10,12,14}, {0,4,5,10,12}, {5,6,8,12,14}, {4,5,9,10,14}, {4,5,8,11,12}, {5,8,10,13,14}, {5,6,8,13,14}, {0,4,5,9,10}, {5,6,8,11,12}, {5,9,10,13,14}, {0,4,5,11,12}]]

set_option maxHeartbeats 4000000 in
theorem row5 : Cover Edge 16 5 := by
  have large₁ : ∀ i, 5 ≤ (core5 i).card := by decide +kernel
  have large₂ : ∀ s i, 5 ≤ (off5 s i).card := by decide +kernel
  have safe₁ : ∀ i j, Adj i j → Disjoint (core5 i) (core5 j) := by decide +kernel
  have safe₂ : ∀ i s j, sees j i = true → Disjoint (core5 i) (off5 s j) :=
    by decide +kernel
  have safe₃ : ∀ s t i j, s≠t → Compatible i j → Disjoint (off5 s i) (off5 t j) :=
    by decide +kernel
  refine ⟨Sum.elim core5 (fun x => off5 x.1 x.2), ?_, ?_⟩
  · rintro (i|⟨s,j⟩)
    · exact large₁ i
    · exact large₂ s j
  · rintro (i|⟨s,i⟩) (j|⟨t,j⟩) h
    · exact safe₁ i j h
    · exact safe₂ i t j h
    · exact (safe₂ j s i h).symm
    · exact safe₃ s t i j h.1 h.2

end Wheel.Template
