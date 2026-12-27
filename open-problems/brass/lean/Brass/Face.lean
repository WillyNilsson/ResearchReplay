import Brass.Paired

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Face (s : Finset E) (x y : E) :=
  ∃ f : Form E, f ≠ 0 ∧ f x = f y ∧ ∀ z ∈ s, f z ≤ f x

variable {s : Finset E} {x x' y z w : E}

theorem Face.rev (h : Face s x y) : Face s y x := by
  obtain ⟨f,n,e,m⟩ := h
  exact ⟨f,n,e.symm,fun z hz => (m _ hz).trans_eq e⟩

theorem Face.peak (h : Face s x y) :
    ∃ f : Form E, f ≠ 0 ∧ f (x-y) = 0 ∧ ∀ z ∈ s, f (z-y) ≤ 0 := by
  obtain ⟨f,n,e,m⟩ := h
  refine ⟨f,n,by simp [e],?_⟩
  intro z hz
  rw [map_sub]
  exact sub_nonpos.mpr ((m _ hz).trans_eq e)

theorem Tri.hard (h : Tri (x'-x) (z-y) (y-x)) (dim : finrank ℝ E = 3)
    {f : Form E} (nf : f ≠ 0) (ex : f (x-y)=0) (ex' : f (x'-y)=0) (ez : f (z-y)=0) :
    False := by
  rw [map_sub] at ex ex'
  exact nf (h.zero_form dim (by rw [map_sub]; linarith) ez (by rw [map_sub]; linarith))

theorem Tri.nonzero (h : Tri (x'-x) (z-y) (y-x)) (dim : finrank ℝ E = 3)
    {a b c : ℝ} (e : x'-y = a•(x-y)+b•(z-y)+c•(w-y)) : c ≠ 0 := by
  obtain ⟨f,_,_,fx,fz,fy,_⟩ := h.forms dim
  intro ec
  have t := congrArg f e
  simp only [map_add,map_smul,smul_eq_mul,fz,ec,mul_zero,zero_mul,add_zero] at t
  rw [map_sub] at fx fy
  rw [map_sub,map_sub] at t
  have u : f x - f y = 0 := by linarith
  rw [u,mul_zero] at t
  linarith

def OppSign (x y : ℝ) := (0 < x ∧ y < 0) ∨ (x < 0 ∧ 0 < y)

theorem face_sign (dim : finrank ℝ E = 3)
    (hx : x ∈ s) (hx' : x' ∈ s) (hz : z ∈ s) (hw : w ∈ s)
    (fxy : Face s x y) (fxy' : Face s x' y)
    (tz : Tri (x'-x) (z-y) (y-x)) (tw : Tri (x'-x) (w-y) (y-x))
    {a b c : ℝ} (ha : 0 < a) (e : x'-y = a•(x-y)+b•(z-y)+c•(w-y)) : OppSign b c := by
  have nc := tz.nonzero dim e
  have nb := tw.nonzero dim (a:=a) (b:=c) (c:=b) (w:=z) (by rw [e]; module)
  rcases lt_or_gt_of_ne nb with bn|bp <;> rcases lt_or_gt_of_ne nc with cn|cp
  · obtain ⟨f,n,r,t⟩ := fxy.peak
    have d := congrArg f e
    simp only [map_add,map_smul,smul_eq_mul,r,mul_zero,zero_add] at d
    have wz := mul_nonneg_of_nonpos_of_nonpos cn.le (t _ hw)
    have bz := mul_nonneg_of_nonpos_of_nonpos bn.le (t _ hz)
    have ex : f (x'-y) = 0 := by linarith [t _ hx']
    have ez : f (z-y) = 0 := by
      by_contra hn
      linarith [mul_pos_of_neg_of_neg bn (lt_of_le_of_ne (t _ hz) hn)]
    exact (tz.hard dim n r ex ez).elim
  · exact .inr ⟨bn,cp⟩
  · exact .inl ⟨bp,cn⟩
  · obtain ⟨f,n,r,t⟩ := fxy'.peak
    have d := congrArg f e
    simp only [map_add,map_smul,smul_eq_mul,r] at d
    have wz := mul_nonpos_of_nonneg_of_nonpos cp.le (t _ hw)
    have bz := mul_nonpos_of_nonneg_of_nonpos bp.le (t _ hz)
    have az := mul_nonpos_of_nonneg_of_nonpos ha.le (t _ hx)
    have ex : f (x-y) = 0 := by
      by_contra hn
      linarith [mul_neg_of_pos_of_neg ha (lt_of_le_of_ne (t _ hx) hn)]
    have ez : f (z-y) = 0 := by
      by_contra hn
      linarith [mul_neg_of_pos_of_neg bp (lt_of_le_of_ne (t _ hz) hn)]
    exact (tz.hard dim n ex r ez).elim

end Brass
