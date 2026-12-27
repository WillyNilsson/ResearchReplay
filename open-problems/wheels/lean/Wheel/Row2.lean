import Wheel.Template

namespace Wheel.Template

def core2 : Fin 5 → Finset (Fin 7) :=
  ![{2,6}, {1,3,4}, {2,5}, {3,4,6}, {1,5}]
def off2 : Fin 2 → Fin 11 → Finset (Fin 7) :=
  ![![{0,3}, {0,3}, {0,2}, {0,3}, {0,5}, {0,3}, {0,2}, {0,3}, {0,2,5}, {0,3}, {0,5}],
    ![{1,4,6}, {1,4}, {2,6}, {1,4,6}, {1,5}, {4,6}, {2,6}, {1,4}, {2,5}, {4,6}, {1,5}]]

set_option maxHeartbeats 4000000 in
theorem row2 : Cover Edge 7 2 := by
  have large₁ : ∀ i, 2 ≤ (core2 i).card := by decide +kernel
  have large₂ : ∀ s i, 2 ≤ (off2 s i).card := by decide +kernel
  have safe₁ : ∀ i j, Adj i j → Disjoint (core2 i) (core2 j) := by decide +kernel
  have safe₂ : ∀ i s j, sees j i = true → Disjoint (core2 i) (off2 s j) :=
    by decide +kernel
  have safe₃ : ∀ s t i j, s≠t → Compatible i j → Disjoint (off2 s i) (off2 t j) :=
    by decide +kernel
  refine ⟨Sum.elim core2 (fun x => off2 x.1 x.2), ?_, ?_⟩
  · rintro (i|⟨s,j⟩)
    · exact large₁ i
    · exact large₂ s j
  · rintro (i|⟨s,i⟩) (j|⟨t,j⟩) h
    · exact safe₁ i j h
    · exact safe₂ i t j h
    · exact (safe₂ j s i h).symm
    · exact safe₃ s t i j h.1 h.2

end Wheel.Template
