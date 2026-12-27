import Wheel.Template

namespace Wheel.Template

def core3 : Fin 5 → Finset (Fin 10) :=
  ![{3,4,9}, {0,5,6}, {3,4,7,8}, {5,6,9}, {0,7,8}]
def off3 : Fin 2 → Fin 11 → Finset (Fin 10) :=
  ![![{1,3,7}, {0,1,7}, {1,3,7}, {1,5,6}, {1,3,7}, {1,3,9}, {1,3,9}, {0,1,5,6}, {1,3,7}, {1,5,6,9}, {0,1,7}],
    ![{2,4,8}, {0,2,8}, {2,4,8}, {2,5,6}, {2,4,8}, {2,4,9}, {2,4,9}, {0,2,5,6}, {2,4,8}, {2,5,6,9}, {0,2,8}]]

set_option maxHeartbeats 4000000 in
theorem row3 : Cover Edge 10 3 := by
  have large₁ : ∀ i, 3 ≤ (core3 i).card := by decide +kernel
  have large₂ : ∀ s i, 3 ≤ (off3 s i).card := by decide +kernel
  have safe₁ : ∀ i j, Adj i j → Disjoint (core3 i) (core3 j) := by decide +kernel
  have safe₂ : ∀ i s j, sees j i = true → Disjoint (core3 i) (off3 s j) :=
    by decide +kernel
  have safe₃ : ∀ s t i j, s≠t → Compatible i j → Disjoint (off3 s i) (off3 t j) :=
    by decide +kernel
  refine ⟨Sum.elim core3 (fun x => off3 x.1 x.2), ?_, ?_⟩
  · rintro (i|⟨s,j⟩)
    · exact large₁ i
    · exact large₂ s j
  · rintro (i|⟨s,i⟩) (j|⟨t,j⟩) h
    · exact safe₁ i j h
    · exact safe₂ i t j h
    · exact (safe₂ j s i h).symm
    · exact safe₃ s t i j h.1 h.2

end Wheel.Template
