import Width.Seed

namespace Width.Seed

set_option maxHeartbeats 200000000
set_option maxRecDepth 10000

theorem obstruction48 : Blocked F := by
  apply obstruction
  · decide +kernel
  · decide +kernel

theorem meet48 : Meet F := by
  apply meet_cert F table
  · decide +kernel
  · decide +kernel

theorem height48 : Heights F h := by
  apply heights_of_data
  decide +kernel

theorem colors48 : Colorable F [] (Fin 4) ∧ Colorable F deleted Bool := by
  have H : ((darts F).all fun d =>
      (four d.1 != four d.2) && (deleted.contains d.1 || deleted.contains d.2 ||
        (two d.1 != two d.2))) = true := by
    decide +kernel
  have h' (x y : V) (e : (x,y) ∈ darts F) :
      four x ≠ four y ∧ (x ∈ deleted ∨ y ∈ deleted ∨ two x ≠ two y) := by
    simpa [or_assoc] using List.all_eq_true.mp H _ e
  constructor
  · refine ⟨four, ?_⟩
    rintro u v (e|e) _ _
    · exact (h' u v e).1
    · exact Ne.symm (h' v u e).1
  · refine ⟨two, ?_⟩
    rintro u v (e|e) hu hv
    · exact ((h' u v e).2.resolve_left hu).resolve_left hv
    · exact Ne.symm (((h' v u e).2.resolve_left hv).resolve_left hu)

end Width.Seed
