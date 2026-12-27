import Wheel.Template

namespace Wheel.Template

def core1 : Fin 5 → Finset (Fin 4) :=
  ![{3}, {0}, {1,2}, {0,3}, {1,2}]
def off1 : Fin 2 → Fin 11 → Finset (Fin 4) :=
  ![![{1}, {1}, {1}, {0}, {1}, {3}, {3}, {0}, {1}, {0,3}, {1}],
    ![{2}, {2}, {2}, {0}, {2}, {3}, {3}, {0}, {2}, {0,3}, {2}]]

set_option maxHeartbeats 4000000 in
theorem row1 : Cover Edge 4 1 := by
  have large₁ : ∀ i, 1 ≤ (core1 i).card := by decide +kernel
  have large₂ : ∀ s i, 1 ≤ (off1 s i).card := by decide +kernel
  have safe₁ : ∀ i j, Adj i j → Disjoint (core1 i) (core1 j) := by decide +kernel
  have safe₂ : ∀ i s j, sees j i = true → Disjoint (core1 i) (off1 s j) :=
    by decide +kernel
  have safe₃ : ∀ s t i j, s≠t → Compatible i j → Disjoint (off1 s i) (off1 t j) :=
    by decide +kernel
  refine ⟨Sum.elim core1 (fun x => off1 x.1 x.2), ?_, ?_⟩
  · rintro (i|⟨s,j⟩)
    · exact large₁ i
    · exact large₂ s j
  · rintro (i|⟨s,i⟩) (j|⟨t,j⟩) h
    · exact safe₁ i j h
    · exact safe₂ i t j h
    · exact (safe₂ j s i h).symm
    · exact safe₃ s t i j h.1 h.2

end Wheel.Template
