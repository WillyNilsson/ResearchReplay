import Kalton.NormPair
import Kalton.CountableHull

/-!
# Generating a norming pair from arbitrary vectors

Alternate a choice of norming vectors with linear operations. Only
countably many scalar operations are needed before taking the closure.
-/
noncomputable section
open Set Cardinal Topology TopologicalSpace
namespace Kalton.Terms

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A common choice of norming vectors and functionals for all stages. -/
structure Choices (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  a : StrongDual ℝ E → E
  b : E → StrongDual ℝ E
  ha : ∀ g, ‖a g‖ ≤ 1 ∧ g (a g) = ‖g‖
  hb : ∀ x, ‖b x‖ ≤ 1 ∧ b x x = ‖x‖

theorem choices (hr : ReflexiveSpace E) : Nonempty (Choices E) := by
  choose b hb using fun x : E ↦ norming x
  have hd (g : StrongDual ℝ E) : ∃ x : E, ‖x‖ ≤ 1 ∧ g x = ‖g‖ := by
    obtain ⟨z,hz⟩ := norming g
    obtain ⟨x,hx⟩ := hr (ev z)
    refine ⟨x,?_,?_⟩
    · have h := ev_le z (ev (b x))
      rw [← hx,NormedSpace.dual_def,hb x, abs_of_nonneg (norm_nonneg _)] at h
      exact h.trans (ev_norm _)
    · rw [← hx,NormedSpace.dual_def] at hz
      exact hz
  choose a ha using hd
  exact ⟨⟨a, fun x ↦ ev (b x), ha, fun x ↦ ⟨ev_norm _,hb x⟩⟩⟩

private def closedLinear (s : Set E)
    (plus : ∀ x ∈ s, ∀ y ∈ s, x + y ∈ s)
    (scale : ∀ n : ℕ, ∀ x ∈ s, denseSeq ℝ n • x ∈ s) :
    Submodule ℝ E := by
  let t := insert (0 : E) s
  have hp (x : E) (hx : x ∈ t) (y : E) (hy : y ∈ t) : x+y ∈ t := by
    rcases hx with rfl | hx
    · rwa [zero_add]
    rcases hy with rfl | hy
    · rw [add_zero]; exact Or.inr hx
    exact Or.inr (plus x hx y hy)
  refine { carrier := closure t, zero_mem' := subset_closure (mem_insert _ _),
           add_mem' := ?_, smul_mem' := ?_ }
  · intro x y hx hy
    have hu (a : E) (ha : a ∈ t) : a+y ∈ closure t :=
      closure_minimal (t := (fun z ↦ a+z) ⁻¹' closure t)
        (fun z hz ↦ subset_closure (hp _ ha z hz))
        (isClosed_closure.preimage (continuous_const.add continuous_id)) hy
    exact closure_minimal (t := (fun z ↦ z+y) ⁻¹' closure t) (fun _ ↦ hu _)
      (isClosed_closure.preimage (continuous_id.add continuous_const)) hx
  · intro r x hx
    apply (denseRange_denseSeq ℝ).induction_on (p := fun c ↦ c • x ∈ closure t) r
    · exact isClosed_closure.preimage (continuous_id.smul continuous_const)
    intro n
    apply closure_minimal (t := (fun z ↦ denseSeq ℝ n • z) ⁻¹' closure t) _
      (isClosed_closure.preimage (continuous_const.smul continuous_id)) hx
    rintro y (rfl | hy)
    · exact subset_closure (show denseSeq ℝ n • (0 : E) ∈ t by simp [t])
    · exact subset_closure (mem_insert_of_mem _ (scale n y hy))

namespace Choices

variable (C : Choices E)

def act : ℕ → E × StrongDual ℝ E → E × StrongDual ℝ E
  | 0, (x,g) => (C.a g,C.b x)
  | n+1, (x,g) => (denseSeq ℝ n • x,denseSeq ℝ n • g)

def left (s : Set (E × StrongDual ℝ E)) : Set E := Prod.fst '' hull C.act s
def right (s : Set (E × StrongDual ℝ E)) : Set (StrongDual ℝ E) := Prod.snd '' hull C.act s

def firstSpace (s : Set (E × StrongDual ℝ E)) : Submodule ℝ E :=
  closedLinear (C.left s)
    (by rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩; exact ⟨a+b,hull_add ha hb,rfl⟩)
    (by rintro n _ ⟨⟨x,g⟩,hx,rfl⟩; exact ⟨_,hull_app hx (n+1),rfl⟩)

def secondSpace (s : Set (E × StrongDual ℝ E)) : Submodule ℝ (StrongDual ℝ E) :=
  closedLinear (C.right s)
    (by rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩; exact ⟨a+b,hull_add ha hb,rfl⟩)
    (by rintro n _ ⟨⟨x,g⟩,hx,rfl⟩; exact ⟨_,hull_app hx (n+1),rfl⟩)

theorem left_norms (s : Set (E × StrongDual ℝ E)) (g : StrongDual ℝ E)
    (hg : g ∈ C.secondSpace s) :
    ‖restrictTo (C.firstSpace s) g‖ = ‖g‖ := by
  have hclosed : IsClosed {f | ‖restrictTo (C.firstSpace s) f‖ = ‖f‖} :=
    by
      have hn := (continuous_norm (E := StrongDual ℝ (C.firstSpace s))).comp (restrictTo (C.firstSpace s)).continuous
      exact isClosed_eq hn continuous_norm
  refine closure_minimal ?_ hclosed (show g ∈ closure (insert 0 (C.right s)) from hg)
  rintro _ (rfl|⟨⟨x,f⟩,hf,rfl⟩)
  · exact show ‖restrictTo (C.firstSpace s) 0‖ = ‖(0 : StrongDual ℝ E)‖ by rw [map_zero,norm_zero]; exact norm_zero (E := StrongDual ℝ (C.firstSpace s))
  · have hm : C.a f ∈ C.firstSpace s := subset_closure
      (show C.a f ∈ insert 0 (C.left s) from Or.inr ⟨_,hull_app hf 0,rfl⟩)
    refine le_antisymm (restrict_le _ _) ?_
    let u : C.firstSpace s := ⟨C.a f,hm⟩
    have h := (restrictTo (C.firstSpace s) f).le_opNorm u
    rw [restrict_eval,show u.val = C.a f from rfl,(C.ha f).2,Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)] at h
    exact h.trans (mul_le_of_le_one_right (norm_nonneg _) (C.ha f).1)

theorem right_norms (s : Set (E × StrongDual ℝ E)) (x : E)
    (hx : x ∈ C.firstSpace s) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ g ∈ C.secondSpace s, ‖g x‖ ≤ ‖g‖ * b) : ‖x‖ ≤ b := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨z,hz,hclose⟩ := Metric.mem_closure_iff.mp
    (show x ∈ closure (insert 0 (C.left s)) from hx) (ε/2) (by linarith)
  rw [dist_eq_norm] at hclose
  rcases hz with rfl | ⟨⟨z,f⟩,hz,rfl⟩
  · rw [sub_zero] at hclose
    linarith
  have hm : C.b z ∈ C.secondSpace s := subset_closure
    (show C.b z ∈ insert 0 (C.right s) from Or.inr ⟨_,hull_app hz 0,rfl⟩)
  have he := (h _ hm).trans (mul_le_of_le_one_left hb (C.hb z).1)
  have hu := (C.b z).le_of_opNorm_le (C.hb z).1 (x-z)
  rw [map_sub,(C.hb z).2,one_mul,Real.norm_eq_abs] at hu
  rw [Real.norm_eq_abs] at he
  change ‖x-z‖ < ε/2 at hclose
  linarith [(abs_le.mp hu).1, le_abs_self (C.b z x),norm_le_norm_sub_add x z]

def pair (s : Set (E × StrongDual ℝ E)) : NormPair E :=
  ⟨C.firstSpace s,C.secondSpace s,isClosed_closure,C.right_norms s,C.left_norms s⟩

theorem mono {s t : Set (E × StrongDual ℝ E)} (h : s ⊆ t) :
    (C.pair s).U ≤ (C.pair t).U ∧ (C.pair s).V ≤ (C.pair t).V :=
  ⟨closure_mono (insert_subset_insert (image_mono (hull_mono h))),
   closure_mono (insert_subset_insert (image_mono (hull_mono h)))⟩

theorem first_eq (s : Set (E × StrongDual ℝ E)) :
    ((C.pair s).U : Set E) = closure (insert 0 (C.left s)) := rfl

theorem left_card {s : Set (E × StrongDual ℝ E)} {c : Cardinal.{u}}
    (hc : ℵ₀ ≤ c) (hs : #s ≤ c) : #(insert 0 (C.left s) : Set E) ≤ c :=
  mk_insert_le.trans (add_small hc (mk_image_le.trans (hull_card hc hs)) (one_le_aleph0.trans hc))

end Choices
end Kalton.Terms
