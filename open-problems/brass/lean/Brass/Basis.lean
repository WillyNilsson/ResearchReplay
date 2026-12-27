import Brass.Imports

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Three independent directions, and hence a basis when the rank is three. -/
def Tri (u v w : E) : Prop :=
  ∀ a b c : ℝ, a • u + b • v + c • w = 0 → a = 0 ∧ b = 0 ∧ c = 0

variable {u v w : E}

theorem Tri.li (h : Tri u v w) : LinearIndependent ℝ ![u,v,w] := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg i
  simp [Fin.sum_univ_succ,← add_assoc] at hg
  obtain ⟨h0,h1,h2⟩ := h _ _ _ hg
  fin_cases i <;> simpa using (by first | exact h0 | exact h1 | exact h2)

theorem Tri.span (h : Tri u v w) (dim : finrank ℝ E = 3) (x : E) :
    ∃ a b c : ℝ, x = a • u + b • v + c • w := by
  have H := h.li.span_eq_top_of_card_eq_finrank (by simp [dim])
  have hx : x ∈ Submodule.span ℝ (Set.range ![u,v,w]) := by rw [H]; trivial
  obtain ⟨g,hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  exact ⟨g 0,g 1,g 2,by simpa [Fin.sum_univ_succ,← add_assoc] using hg.symm⟩

theorem Tri.forms (h : Tri u v w) (dim : finrank ℝ E = 3) :
    ∃ f g k : E →ₗ[ℝ] ℝ, f u = 1 ∧ f v = 0 ∧ f w = 0 ∧
      g u = 0 ∧ g v = 1 ∧ g w = 0 ∧ k u = 0 ∧ k v = 0 ∧ k w = 1 := by
  let B := Basis.mk h.li (h.li.span_eq_top_of_card_eq_finrank (by simp [dim])).ge
  have hu : B 0 = u := by simp [B]
  have hv : B 1 = v := by simp [B]
  have hw : B 2 = w := by simp [B]
  refine ⟨B.coord 0,B.coord 1,B.coord 2,?_⟩
  rw [← hu,← hv,← hw]
  norm_num [Basis.coord_apply,Finsupp.single_apply]
  decide

theorem Tri.zero_form (h : Tri u v w) (dim : finrank ℝ E = 3) {f : E →ₗ[ℝ] ℝ}
    (hu : f u = 0) (hv : f v = 0) (hw : f w = 0) : f = 0 := by
  ext x
  obtain ⟨a,b,c,rfl⟩ := h.span dim x
  simp [hu,hv,hw]

theorem Tri.reverse (h : Tri u v w) : Tri w v u := by
  intro a b c he
  obtain ⟨e0,e1,e2⟩ := h c b a (by simpa [add_assoc,add_comm,add_left_comm] using he)
  exact ⟨e2,e1,e0⟩

theorem Tri.rotate (h : Tri u v w) : Tri v w u := by
  intro a b c he
  obtain ⟨e0,e1,e2⟩ := h c a b (by simpa [add_assoc,add_comm,add_left_comm] using he)
  exact ⟨e1,e2,e0⟩
end Brass
