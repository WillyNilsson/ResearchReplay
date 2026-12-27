import Width.Checks

/-! A graph theorem with no topological or geometric hypotheses. The graph
    has vertex type Fin 48 and edge relation Edge Seed.F. -/
namespace Width
open Seed

theorem solid_share (u v : V) (b : Bool) (e : Solid F u v b) :
    Share F u v b := by
  obtain ⟨uv|vu,rfl⟩ := e
  · obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp uv
    refine ⟨f,hf,.inl ?_⟩
    simp [boundary] at he
    simp [steps]
    grind
  obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp vu
  refine ⟨f,hf,.inr ?_⟩
  simp [boundary] at he
  simp [steps]
  grind

theorem shortest :
    ∀ x l, Walk (Solid F) x x true l → 7 ≤ l.length :=
  fun _ _ w => short_bound height48 solid_share w

def seven : List V := [3,40,38,14,23,25,18]

theorem loop7 : Walk (Solid F) 3 3 true seven := by
  have move (u v : V) (e : (darts F).contains (u,v) || (darts F).contains (v,u)) :
      Solid F u v true := by
    refine ⟨?_,rfl⟩
    simpa [Edge] using e
  exact Walk.cons (move 3 40 (by decide +kernel))
       (.cons (move 40 38 (by decide +kernel))
       (.cons (move 38 14 (by decide +kernel))
       (.cons (move 14 23 (by decide +kernel))
       (.cons (move 23 25 (by decide +kernel))
       (.cons (move 25 18 (by decide +kernel))
       (.cons (move 18 3 (by decide +kernel)) (.nil 3)))))))

theorem width_counterexample :
    Meet F ∧ ¬ Colorable F [] (Fin 3) ∧ Colorable F [] (Fin 4) ∧
    (∀ S : List V, S.length < 7 → ¬Colorable F S Bool) ∧
    (∃ S : List V, S.Nodup ∧ S.length = 7 ∧ Colorable F S Bool) ∧
    (∀ x l, Walk (Solid F) x x true l → 7 ≤ l.length) ∧
    (∃ x l, Walk (Solid F) x x true l ∧ l.Nodup ∧ l.length = 7) ∧
    48 < 7 ^ 2 := by
  exact ⟨meet48, not_three F obstruction48, colors48.1,
         deletion F obstruction48 height48, ⟨deleted,by decide +kernel,rfl,colors48.2⟩,
         shortest, ⟨3,seven,loop7,by decide +kernel,rfl⟩,by decide⟩

#print axioms Width.width_counterexample
end Width
