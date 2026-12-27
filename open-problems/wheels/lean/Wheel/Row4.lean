import Wheel.Template

namespace Wheel.Template

def core4 : Fin 5 → Finset (Fin 13) :=
  ![{5,6,10,11}, {0,3,7,12}, {5,6,8,9}, {7,10,11,12}, {0,3,8,9}]
def off4 : Fin 2 → Fin 11 → Finset (Fin 13) :=
  ![![{0,1,2,6}, {0,1,2,12}, {1,2,5,6}, {0,1,2,12}, {0,1,2,6,8}, {1,2,6,10}, {1,2,5,6,10}, {0,1,2,12}, {1,2,5,6,8}, {1,2,10,12}, {0,1,2,8}],
    ![{3,4,7,9,11}, {3,4,7,9}, {4,5,9,11}, {3,4,7,11}, {3,4,8,9}, {4,7,10,11}, {4,5,10,11}, {3,4,7,12}, {4,5,8,9}, {4,7,10,11}, {3,4,8,9}]]

set_option maxHeartbeats 4000000 in
theorem row4 : Cover Edge 13 4 := by
  have large₁ : ∀ i, 4 ≤ (core4 i).card := by decide +kernel
  have large₂ : ∀ s i, 4 ≤ (off4 s i).card := by decide +kernel
  have safe₁ : ∀ i j, Adj i j → Disjoint (core4 i) (core4 j) := by decide +kernel
  have safe₂ : ∀ i s j, sees j i = true → Disjoint (core4 i) (off4 s j) :=
    by decide +kernel
  have safe₃ : ∀ s t i j, s≠t → Compatible i j → Disjoint (off4 s i) (off4 t j) :=
    by decide +kernel
  refine ⟨Sum.elim core4 (fun x => off4 x.1 x.2), ?_, ?_⟩
  · rintro (i|⟨s,j⟩)
    · exact large₁ i
    · exact large₂ s j
  · rintro (i|⟨s,i⟩) (j|⟨t,j⟩) h
    · exact safe₁ i j h
    · exact safe₂ i t j h
    · exact (safe₂ j s i h).symm
    · exact safe₃ s t i j h.1 h.2

end Wheel.Template
