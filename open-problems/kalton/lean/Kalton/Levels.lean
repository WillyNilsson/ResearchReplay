import Kalton.FixedTests
import Kalton.Anchor

/-!
# Comparing profiles at a given set of blocks

The two directed inequalities compare distances to a subspace and to
the larger subspace obtained by allowing every coordinate outside the
current set. The scalar tests at points of the current subspace restore
the information lost by this relaxation.
-/
noncomputable section
open Set Filter Topology
namespace Kalton.Bands
open Profile

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (B : Bands E)

/-- The directed comparison. -/
def Half (A : Set B.I) (P Q : Profile E) (r : ℝ) : Prop :=
  ∀ C ⊆ A, B.valAt P C - B.valAt (pt Q.x) (A \ C)ᶜ ≤ r

structure Good (A : Set B.I) (P Q : Profile E) (r : ℝ) : Prop where
  left : B.Half A P Q r
  right : B.Half A Q P r
  test : ∀ w ∈ B.space A, anchor P Q w ≤ r

def adm (P Q : Profile E) : Set ℝ := {r | ∃ A : Set B.I, A.Finite ∧ B.Good A P Q r}

def gap (P Q : Profile E) := sInf (B.adm P Q)

variable {B} {A D : Set B.I} {P Q : Profile E} {r s : ℝ}

theorem Half.mono (h : B.Half A P Q r) (ht : r ≤ s) : B.Half A P Q s :=
  fun _ hc ↦ (h _ hc).trans ht

theorem Good.mono (h : B.Good A P Q r) (ht : r ≤ s) : B.Good A P Q s :=
  ⟨h.left.mono ht,h.right.mono ht,fun w hw ↦ (h.test w hw).trans ht⟩

theorem Good.flip (h : B.Good A P Q r) : B.Good A Q P r :=
  ⟨h.right,h.left,fun w hw ↦ (anchor_comm _ _ _).trans_le (h.test w hw)⟩

theorem Good.nonneg (h : B.Good A P Q r) : 0 ≤ r :=
  (anchor_pos _ _ _).trans (h.test 0 (B.space _).zero_mem)

variable (B)

theorem any_level (A : Set B.I) (P Q : Profile E) : B.Good A P Q (P.F 0 + Q.F 0) := by
  constructor
  · intro C _
    linarith [B.val_zero P C, B.val_nonneg (pt Q.x) (A \ C)ᶜ, Q.nonneg 0]
  · intro C _
    linarith [B.val_zero Q C, B.val_nonneg (pt P.x) (A \ C)ᶜ, P.nonneg 0]
  · exact fun _ _ ↦ anchor_bound _ _ _

theorem adm_nonempty (P Q : Profile E) : (B.adm P Q).Nonempty :=
  ⟨_,∅,finite_empty,B.any_level _ P Q⟩

theorem gap_le {A : Set B.I} (ha : A.Finite) (h : B.Good A P Q r) : B.gap P Q ≤ r := by
  refine csInf_le ?_ ⟨A,ha,h⟩
  refine ⟨0,?_⟩
  rintro t ⟨S,_,ht⟩
  exact ht.nonneg

theorem near_level (h : B.gap P Q < r) : ∃ A : Set B.I, A.Finite ∧ B.Good A P Q r := by
  by_contra hn
  apply h.not_ge
  apply le_csInf (B.adm_nonempty P Q)
  rintro t ⟨A,ha,ht⟩
  exact le_of_not_gt (fun he ↦ hn ⟨A,ha,ht.mono he.le⟩)

theorem gap_comm (P Q : Profile E) : B.gap P Q = B.gap Q P := by
  unfold gap
  congr 1
  ext t
  exact ⟨fun ⟨A,ha,h⟩ ↦ ⟨A,ha,h.flip⟩,fun ⟨A,ha,h⟩ ↦ ⟨A,ha,h.flip⟩⟩

theorem gap_nonneg (P Q : Profile E) : 0 ≤ B.gap P Q := by
  apply le_csInf (B.adm_nonempty P Q)
  rintro t ⟨A,ha,h⟩
  exact h.nonneg

variable {B} {x y z : E}

/-- An equivalent inequality in which the test set is unrestricted.
Intersection of sets then composes the directed inequalities. -/
theorem Half.transfer (h : B.Half A (pt x) (pt y) r) (W : Set B.I) :
    B.valAt (pt x) Wᶜ - B.valAt (pt y) (A ∩ W)ᶜ ≤ r := by
  have hh := h (A \ W) diff_subset
  have he : A \ (A \ W) = A ∩ W := by ext i; simp
  rw [he, show (pt y).x = y from rfl] at hh
  have ht : A \ W ⊆ Wᶜ := fun _ h' ↦ h'.2
  linarith [B.val_mono (pt x) ht]

theorem Half.chain (h : B.Half A (pt x) (pt y) r) (k : B.Half D (pt y) (pt z) s) :
    B.Half (A ∩ D) (pt x) (pt z) (r+s) := by
  intro C _
  have hx := h.transfer Cᶜ
  rw [compl_compl] at hx
  have hy := k.transfer (A ∩ Cᶜ)
  have he : D ∩ (A ∩ Cᶜ) = (A ∩ D) \ C := by ext i; simp; tauto
  rw [he] at hy
  rw [show (pt z).x = z from rfl]
  linarith

theorem Good.chain (h : B.Good A (pt x) (pt y) r) (k : B.Good D (pt y) (pt z) s) :
    B.Good (A ∩ D) (pt x) (pt z) (r+s) := by
  refine ⟨h.left.chain k.left,?_,?_⟩
  · rw [inter_comm,add_comm]
    exact k.right.chain h.right
  intro w hw
  exact (anchor_tri _ (pt y) _ _).trans (add_le_add
    (h.test _ (B.space_mono inter_subset_left hw))
    (k.test _ (B.space_mono inter_subset_right hw)))

theorem Good.lower (h : B.Good A (pt x) (pt y) r) (hr : ReflexiveSpace E) : ‖x-y‖/3 ≤ r := by
  have ht := h.right A (Subset.refl _)
  have he : B.valAt (pt x) (A \ A)ᶜ = 0 := by
    refine le_antisymm ?_ (B.val_nonneg _ _)
    have hm : x ∈ B.space (A \ A)ᶜ := by
      intro i hi
      simp at hi
    have hu : B.valAt (pt x) (A \ A)ᶜ ≤ ‖x-x‖ := B.val_le _ hm
    simpa using hu
  rw [show (pt x).x = x from rfl,he, sub_zero] at ht
  obtain ⟨w,hw,hv,_⟩ := B.minimizer hr (pt y) A
  exact anchor_lower x y w (hv.trans_le ht) (h.test _ hw)

theorem gap_lower (B : Bands E) (hr : ReflexiveSpace E) (x y : E) :
    ‖x-y‖/3 ≤ B.gap (pt x) (pt y) := by
  apply le_csInf (B.adm_nonempty _ _)
  rintro t ⟨A,_,h⟩
  exact h.lower hr

theorem gap_tri (B : Bands E) (x y z : E) :
    B.gap (pt x) (pt z) ≤ B.gap (pt x) (pt y) + B.gap (pt y) (pt z) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨A,ha,h⟩ := B.near_level (P := pt x) (Q := pt y)
    (lt_add_of_pos_right _ (show 0 < ε/2 by linarith))
  obtain ⟨D,_,k⟩ := B.near_level (P := pt y) (Q := pt z)
    (lt_add_of_pos_right _ (show 0 < ε/2 by linarith))
  exact (B.gap_le (ha.inter_of_left _) (h.chain k)).trans (by linarith)

theorem all_coordinates (B : Bands E) (x y : E) : B.Good univ (pt x) (pt y) ‖x-y‖ := by
  constructor
  · intro C _
    rw [show (univ \ C)ᶜ = C by ext; simp]
    exact sub_le_iff_le_add'.mpr (B.val_pt_lip _ _ _)
  · intro C _
    rw [show (univ \ C)ᶜ = C by ext; simp,norm_sub_rev x y]
    exact sub_le_iff_le_add'.mpr (B.val_pt_lip _ _ _)
  · exact fun _ _ ↦ anchor_short _ _ _

end Kalton.Bands
