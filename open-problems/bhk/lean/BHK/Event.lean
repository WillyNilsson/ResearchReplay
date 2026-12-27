import BHK.Basic

namespace BHK
open E V

variable {ω : Config} {z : V}

def fromS (ω : Config) : V → Prop
  | s => True
  | t => False
  | u => ω X
  | v => ω X ∧ ω bridge
  | a => ω stA ∨ ω X ∧ ω ua
  | b => ω X ∧ ω bridge ∧ ω vb

def fromT (ω : Config) : V → Prop
  | s => False
  | t => True
  | u => ω Y ∧ ω bridge
  | v => ω Y
  | a => ω Y ∧ ω bridge ∧ ω ua
  | b => ω stB ∨ ω Y ∧ ω vb

theorem reachS (h : Reach ω s z) : fromS ω z := by
  induction h with
  | refl => trivial
  | step _ ac op ih =>
    cases ac <;> simp only [fromS] at * <;> first | contradiction | exact op | tauto

theorem reachT (h : Reach ω t z) : fromT ω z := by
  induction h with
  | refl => trivial
  | step _ ac op ih =>
    cases ac <;> simp only [fromT] at * <;> first | contradiction | exact op | tauto

def collision (ω : Config) : Prop :=
  ω bridge ∧ (ω X ∧ ω Y ∨ ω X ∧ ω vb ∧ ω stB ∨ ω Y ∧ ω ua ∧ ω stA)

theorem collides (hs : Reach ω s z) (ht : Reach ω t z) : collision ω := by
  have a₁ := reachS hs
  have a₂ := reachT ht
  cases z <;> simp only [fromS, fromT] at a₁ a₂ <;> unfold collision <;> tauto

theorem Q_iff (ω : Config) : Q ω ↔ ¬collision ω := by
  rw [Q, Set.disjoint_left]
  refine ⟨?_, fun hc _ hs ht => hc (collides (reachable hs) (reachable ht))⟩
  intro h c
  have bad (w : V) (hs : Reach ω s w) (ht : Reach ω t w)
      (ws : w ≠ s) (wt : w ≠ t) : False :=
    h (reached_mem hs ws) (reached_mem ht wt)
  rcases c with ⟨ho, ⟨hx, hy⟩ | ⟨hx, hv, hb⟩ | ⟨hy, hu, ha⟩⟩
  · exact bad v (.step (.step .refl .su hx) .uv ho)
      (.step .refl .tv hy) (by decide) (by decide)
  · exact bad b (.step (.step (.step .refl .su hx) .uv ho) .vb hv)
      (.step .refl .tb hb) (by decide) (by decide)
  · exact bad a (.step .refl .sa ha)
      (.step (.step (.step .refl .tv hy) .vu ho) .ua hu) (by decide) (by decide)

theorem roots_iff (ω : Config) : Q ω ↔ Disjoint {x | Reach ω s x} {x | Reach ω t x} := by
  rw [Q_iff, Set.disjoint_left]
  refine ⟨fun h _ hs ht => h (collides hs ht), ?_⟩
  intro h
  apply (Q_iff ω).mp
  exact Set.disjoint_left.mpr fun _ hs ht => h (reachable hs) (reachable ht)

end BHK
