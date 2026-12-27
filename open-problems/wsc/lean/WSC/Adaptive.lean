import WSC.Balance

/-!
# Adaptive selection from a commuting kernel

A strict lower bound on an iterated limit survives one choice on
either side. We can therefore advance whichever trace has smaller
current mass. There is no bounded-depth assumption.
-/
noncomputable section
open Filter Set
namespace WSC

abbrev Kernel := Trace → Trace → ℝ

def Far (D : Kernel) (r : ℝ) (P Q : Law) : Prop :=
  ∃ s > r, ∀ᶠ x in P, ∀ᶠ y in Q, s ≤ D x y

def Commutes (D : Kernel) : Prop :=
  ∀ r P Q, Far D r P Q → Far D r Q P

variable {D : Kernel} {r η : ℝ} {x y : Trace} {t : ℕ} {P Q : Plan} {G : Trace → Prop}

theorem mass_grows (P : Plan) (x : Trace) : ∀ᶠ z in P.run x, mass x ≤ mass z := by
  induction P generalizing x with
  | stop => exact Plan.at_stop.mpr le_rfl
  | ask w k ih =>
    rw [Plan.at_ask]
    apply Eventually.of_forall
    intro i
    exact (ih i ((i,w)::x)).mono fun _ hz ↦
      (le_add_of_nonneg_right (NNRat.cast_nonneg w)).trans hz

def Goal (G : Trace → Prop) (P : Plan) (x : Trace) : Prop :=
  ∀ᶠ z in P.run x, mass z = 1 ∧ G z

theorem Goal.le (h : Goal G P x) : mass x ≤ 1 := by
  obtain ⟨z,hz,hz',_⟩ := ((mass_grows P x).and h).exists
  exact hz.trans hz'.le

theorem one_choice {w : ℚ≥0} {k : ℕ → Plan} {A : Law}
    (h : Goal G (.ask w k) x) (hD : Far D r ((Plan.ask w k).run x) A) (t : ℕ) :
    ∃ i > t, Goal G (k i) ((i,w)::x) ∧ Far D r ((k i).run ((i,w)::x)) A := by
  obtain ⟨s,hs,hh⟩ := hD
  obtain ⟨i,hi,hi',he⟩ := ((tailU t).and ((Plan.at_ask.mp h).and (Plan.at_ask.mp hh))).exists
  exact ⟨i,hi,hi',s,hs,he⟩

theorem adaptive (hd : Commutes D) (hη : 0 < η) (hP : Goal G P x) (hQ : Goal G Q y)
    (hB : Balanced η x y t) (hF : Far D r (P.run x) (Q.run y)) :
    ∃ a b s, mass a = 1 ∧ G a ∧ mass b = 1 ∧ G b ∧ Balanced η a b s ∧ r < D a b := by
  induction P generalizing Q x y t with
  | stop =>
    obtain ⟨hx,hg⟩ := Plan.at_stop.mp hP
    induction Q generalizing y t with
    | stop =>
      obtain ⟨hy,hg'⟩ := Plan.at_stop.mp hQ
      obtain ⟨s,hs,hh⟩ := hF
      exact ⟨x,y,t,hx,hg,hy,hg',hB,hs.trans_le (Plan.at_stop.mp (Plan.at_stop.mp hh))⟩
    | ask w k ih =>
      obtain ⟨i,hi,hi',he⟩ := one_choice hQ (hd _ _ _ hF) t
      exact ih i hi' (hB.move hη (hQ.le.trans hx.ge) hi.le w) (hd _ _ _ he)
  | ask w k ih =>
    induction Q generalizing y t with
    | stop =>
      have hy := (Plan.at_stop.mp hQ).1
      obtain ⟨i,hi,hi',he⟩ := one_choice hP hF t
      exact ih i hi' hQ (hB.symm.move hη (hP.le.trans hy.ge) hi.le w).symm he
    | ask v l jh =>
      rcases le_total (mass x) (mass y) with hm|hm
      · obtain ⟨i,hi,hi',he⟩ := one_choice hP hF t
        exact ih i hi' hQ (hB.symm.move hη hm hi.le w).symm he
      · obtain ⟨i,hi,hi',he⟩ := one_choice hQ (hd _ _ _ hF) t
        exact jh i hi' (hB.move hη hm hi.le v) (hd _ _ _ he)

theorem close_pair {A : Type*} {F : A → ℕ → ℝ} (hf : ∀ a i, |F a i| ≤ 1) {e : ℝ}
    (hd : Commutes D) (hη : 0 < η)
    (hP : Goal (fun x ↦ G x ∧ ∀ a, charge (F a) η x ≤ e) P [])
    (hF : Far D r (P.run []) (P.run [])) :
    ∃ a b, mass a = 1 ∧ G a ∧ mass b = 1 ∧ G b ∧ r < D a b ∧
      ∀ p, |score (F p) a - score (F p) b| ≤ η + 4*e := by
  obtain ⟨a,b,t,ha,⟨ga,ca⟩,hb,⟨gb,cb⟩,hB,h⟩ :=
    adaptive hd hη hP hP (Or.inl (lead_nil η)) hF
  exact ⟨a,b,ha,ga,hb,gb,h, fun p ↦ hB.finish ha hb (hf p) (ca p) (cb p)⟩

end WSC
