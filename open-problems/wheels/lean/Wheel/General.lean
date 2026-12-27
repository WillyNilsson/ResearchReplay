import Wheel.Config
import Wheel.Det

namespace Wheel
noncomputable section

/-- A common auxiliary ray off all relevant planes. -/
theorem finite_det (s : Finset (Pt × Pt)) :
    ∃ r : Pt, ∀ e ∈ s, (∃ q, det q e.1 e.2 ≠ 0) → det r e.1 e.2 ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert e s _ ih =>
    obtain ⟨r, hr⟩ := ih
    by_cases h : ∃ q, det q e.1 e.2 ≠ 0
    · obtain ⟨q,hq⟩ := h
      let bad : Pt × Pt → ℝ := fun f => -(det r f.1 f.2) / det q f.1 f.2
      obtain ⟨t, ht⟩ := ((insert e s).image bad).exists_notMem
      refine ⟨r + t • q, ?_⟩
      intro f hf hf'
      rw [det_shift]
      by_cases h0 : det q f.1 f.2 = 0
      · rw [h0,mul_zero,add_zero]
        rcases Finset.mem_insert.mp hf with rfl|hs
        · exact (hq h0).elim
        · exact hr f hs hf'
      · intro heq
        have hbad : bad f=t := (div_eq_iff h0).2 (by linarith)
        exact ht (Finset.mem_image.mpr ⟨f,hf,hbad⟩)
    · refine ⟨r, ?_⟩
      intro f hf hf'
      rcases Finset.mem_insert.mp hf with rfl|hs
      · exact (h hf').elim
      · exact hr f hs hf'

namespace Config
variable {V : Type*} (C : Config V)

def Generic (r : Pt) : Prop :=
  ∀ {x y u v : V}, C.E x y → C.E u v →
    C.dir x y ≠ C.dir u v → C.dir x y ≠ -C.dir u v →
    det r (C.dir x y) (C.dir u v) ≠ 0

theorem generic_exists [Fintype V] : ∃ r, C.Generic r := by
  classical
  let dirs : Finset Pt := Finset.univ.image (fun xy : V × V => C.dir xy.1 xy.2)
  have hem (x y : V) : C.dir x y ∈ dirs :=
    Finset.mem_image.mpr ⟨(x,y), Finset.mem_univ _, rfl⟩
  obtain ⟨r,hr⟩ := finite_det (dirs ×ˢ dirs)
  refine ⟨r,?_⟩
  intro x y u v h₁ h₂ hne hneg
  exact hr (C.dir x y,C.dir u v) (Finset.mem_product.mpr ⟨hem x y,hem u v⟩)
    (det_exists h₁ h₂ hne hneg)

theorem corner {r : Pt} (hr : C.Generic r) {x u v : V}
    (hu : C.E x u) (hv : C.E x v) (hne : u≠v) :
    det r (C.dir x u) (C.dir x v) ≠ 0 := by
  apply hr hu hv
  · intro h
    exact hne (C.inj (sub_right_inj.mp h))
  · intro h
    have H := C.small v u
    rw [show C.p v - C.p u = C.dir x u - C.dir x v by unfold dir; abel,
      h, show - C.dir x v - C.dir x v = (-2 : ℝ) • (C.dir x v) by
        rw [neg_smul,two_smul]; abel, norm_smul, show ‖C.dir x v‖=1 from hv] at H
    norm_num at H

end Config
end
end Wheel

