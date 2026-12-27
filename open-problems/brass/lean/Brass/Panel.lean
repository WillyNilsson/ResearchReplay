import Brass.Face

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Separate (s : Finset E) (y z : E) :=
  ∀ x ∈ s, ∀ x' ∈ s, x ≠ x' → Tri (x'-x) (z-y) (y-x)

variable {s : Finset E} {x x' y z w : E}

theorem Separate.rev (h : Separate s y z) : Separate s z y := by
  intro u hu v hv ne a b c e
  have t := h u hu v hv ne a (c-b) c (by
    calc
      _ = a • (v-u) + b • (y-z) + c • (z-u) := by module
      _ = 0 := e)
  exact ⟨t.1,by linarith [t.2.1,t.2.2],t.2.2⟩

theorem Separate.form (h : Separate s y z) (n : 3 < #s)
    (dim : finrank ℝ E = 3) (w : E) :
    ∃ f : Form E, f ≠ 0 ∧ f (z-y)=0 ∧ f (w-y)=0 := by
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < #s by omega)
  obtain ⟨f,g,k,fx,fz,fy,_,_,_,kx,kz,ky⟩ := (h a ha b hb ne).forms dim
  by_cases e : f (w-y) = 0
  · exact ⟨f,fun q => by simp [q] at fx,fz,e⟩
  let l := f (w-y) • k - k (w-y) • f
  refine ⟨l,?_,by simp [l,kz,fz],by simp [l]; ring⟩
  intro eq
  have t : l (y-a) = f (w-y) := by simp [l,fy,ky]
  exact e (t.symm.trans (by simp [eq]))

def side (t : ℝ) : Fin 3 := if t<0 then 0 else if t=0 then 1 else 2

theorem same_side {x y : ℝ} (h : side x = side y) (hn : ¬ (x=0 ∧ y=0)) :
    x ≠ 0 ∧ 0 < y/x := by
  unfold side at h
  split_ifs at h with a b c d <;> first | contradiction | norm_num at h
  all_goals
    first
    | exact ⟨ne_of_lt (by assumption),div_pos_of_neg_of_neg (by assumption) (by assumption)⟩
    | exact ⟨ne_of_gt (by grind),div_pos (by grind) (by grind)⟩


theorem Separate.same (h : Separate s y z) (n : 3 < #s)
    (dim : finrank ℝ E = 3) (nz : z ≠ y) (nw : ¬ Along (z-y) (w-y)) :
    ∃ x ∈ s, ∃ x' ∈ s, x ≠ x' ∧
      ∃ a b c : ℝ, 0 < a ∧ x'-y = a • (x-y) + b • (z-y) + c • (w-y) := by
  obtain ⟨f,nf,fz,fw⟩ := h.form n dim w
  obtain ⟨u,hu,v,hv,ne,e⟩ :=
    exists_ne_map_eq_of_card_lt_of_maps_to (s:=s) (t:=(univ:Finset (Fin 3)))
      (by simpa using n) (f:=fun a => side (f (a-y))) (by intro a b; simp)
  have both : ¬ (f (u-y)=0 ∧ f (v-y)=0) := fun t => (h u hu v hv ne).hard dim nf t.1 t.2 fz
  obtain ⟨fu,ratio⟩ := same_side e both
  have tri : Tri (z-y) (w-y) (u-y) := by
    refine tri_of_independent (sub_ne_zero.mpr nz) nw ?_
    intro a b t
    exact fu (by rw [t,map_add,map_smul,map_smul,fz,fw]; simp)
  obtain ⟨b,c,a,t⟩ := tri.span dim (v-y)
  have eq : f (v-y) = a * f (u-y) := by rw [t,map_add,map_add,map_smul,map_smul,map_smul,fz,fw]; simp
  rw [eq,mul_div_cancel_right₀ _ fu] at ratio
  exact ⟨u,hu,v,hv,ne,a,b,c,ratio,by rw [t]; module⟩

theorem no_panel (V : Finset E) (sub : s ⊆ V) (n : 3 < #s) (dim : finrank ℝ E = 3)
    (hy : y ∈ V) (hz : z ∈ V) (hw : w ∈ V)
    (nz : z ≠ y) (nw : ¬ Along (z-y) (w-y))
    (yz : Separate s y z) (yw : Separate s y w) (zw : Separate s z w)
    (face : ∀ a ∈ s, Face V a y ∧ Face V a z ∧ Face V a w) : False := by
  obtain ⟨u,hu,v,hv,ne,a,b,c,ha,e⟩ := yz.same n dim nz nw
  have h₁ := face_sign dim (sub hu) (sub hv) hz hw (face _ hu).1 (face _ hv).1
    (yz _ hu _ hv ne) (yw _ hu _ hv ne) ha e
  have h₂ := face_sign dim (sub hu) (sub hv) hy hw (face _ hu).2.1 (face _ hv).2.1
    (yz.rev _ hu _ hv ne) (zw _ hu _ hv ne) ha
    (show v-z = a • (u-z) + (1-a-b-c) • (y-z) + c • (w-z) by
      calc
        _ = (v-y) + (y-z) := by abel
        _ = _ := by rw [e]; module)
  have h₃ := face_sign dim (sub hu) (sub hv) hy hz (face _ hu).2.2 (face _ hv).2.2
    (yw.rev _ hu _ hv ne) (zw.rev _ hu _ hv ne) ha
    (show v-w = a • (u-w) + (1-a-b-c) • (y-w) + b • (z-w) by
      calc
        _ = (v-y) + (y-w) := by abel
        _ = _ := by rw [e]; module)
  unfold OppSign at *
  rcases h₁ with ⟨r₁,r₂⟩|⟨r₁,r₂⟩ <;> rcases h₂ with ⟨r₁,r₂⟩|⟨r₁,r₂⟩ <;>
    rcases h₃ with ⟨r₁,r₂⟩|⟨r₁,r₂⟩ <;> linarith

end Brass
