import Embeddings.Ball

/-!
# An explicit family of renormed ℓ¹ spaces

The nth block is the graph of synthesis against the family of input vectors
of norm at most n, with all other vectors replaced by zero. No theory of
Lipschitz-free spaces is needed for the formal counterexample.
-/
noncomputable section
open Filter Topology Set
namespace Coarse

variable {A : Type*} [NormedAddCommGroup A]

def clip (n : ℕ) (x : A) : A := if ‖x‖ ≤ n then x else 0

lemma clip_le (n : ℕ) (x : A) : ‖clip n x‖ ≤ n := by
  rw [clip]
  split
  · assumption
  · simp

lemma clip_le' (n : ℕ) (x : A) : ‖clip n x‖ ≤ ‖x‖ := by
  rw [clip]
  split <;> simp

variable [NormedSpace ℝ A]

lemma synth_bound (n : ℕ) (f : One A) (x : A) :
    ‖f x • clip n x‖ ≤ (n : ℝ) * ‖f x‖ := by
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (clip_le n x) (norm_nonneg _)

variable [CompleteSpace A]

lemma synth_summable (n : ℕ) (f : One A) :
    Summable fun x => f x • clip n x :=
  ((sum_norm f).summable.mul_left (n : ℝ)).of_norm_bounded (synth_bound n f)

def synth (n : ℕ) : One A →L[ℝ] A :=
  LinearMap.mkContinuous
    ({ toFun := fun f => ∑' x, f x • clip n x
       map_add' := by
         intro f g
         simp only [lp.coeFn_add, Pi.add_apply, add_smul]
         exact Summable.tsum_add (synth_summable n f) (synth_summable n g)
       map_smul' := by
         intro c f
         simp only [lp.coeFn_smul, Pi.smul_apply, smul_assoc, RingHom.id_apply]
         exact (synth_summable n f).tsum_const_smul c } : One A →ₗ[ℝ] A)
    n (fun f => (synth_summable n f).hasSum.norm_le_of_bounded
       ((sum_norm f).mul_left (n : ℝ)) (synth_bound n f))

open scoped Classical in
def atom (x : A) : One A := lp.single 1 x (1 : ℝ)

omit [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A] in
@[simp] lemma atom_norm (x : A) : ‖atom x‖ = 1 := by
  classical
  rw [atom, lp.norm_single (by norm_num)]
  simp

@[simp] lemma synth_atom (n : ℕ) (x : A) : synth n (atom x) = clip n x := by
  classical
  have ha := hasSum_single (f := fun z => atom x z • clip n z) x
    (fun z hz => by simp only [atom, lp.single_apply_ne _ _ _ hz, zero_smul])
  change ∑' z, atom x z • clip n z = clip n x
  rw [ha.tsum_eq, atom, lp.single_apply_self, one_smul]

def graph (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    (n : ℕ) : Submodule ℝ (One A × A) :=
  (synth n).toLinearMap.graph

abbrev Block (A : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    (n : ℕ) := ↥(graph A n)

instance block_complete (n : ℕ) : CompleteSpace (Block A n) := by
  have hc : IsClosed (graph A n : Set (One A × A)) :=
    isClosed_eq continuous_snd ((synth n).continuous.comp continuous_fst)
  exact hc.completeSpace_coe

def first (n : ℕ) (u : Block A n) : One A := u.val.1

lemma first_uc (n : ℕ) : UniformContinuous (first (A := A) n) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨ε, hε, fun x y h => ?_⟩
  rw [dist_eq_norm] at h ⊢
  exact (norm_fst_le (x - y).val).trans_lt h

lemma first_lower (n : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ x y : Block A n, ‖x - y‖ ≤ C * ‖first n x - first n y‖ := by
  refine ⟨(n:ℝ)+1, by positivity, fun x y => ?_⟩
  let z := x - y
  have hz : z.val.2 = synth n z.val.1 := z.property
  change ‖z.val‖ ≤ ((n : ℝ) + 1) * ‖z.val.1‖
  rw [Prod.norm_def, hz, add_mul, one_mul]
  have hs : ‖synth n z.val.1‖ ≤ (n : ℝ) * ‖z.val.1‖ :=
    (synth_summable n z.val.1).hasSum.norm_le_of_bounded
       ((sum_norm z.val.1).mul_left (n : ℝ)) (synth_bound n z.val.1)
  exact max_le (le_add_of_nonneg_left (by positivity))
    (hs.trans (le_add_of_nonneg_right (norm_nonneg _)))

def mark (n : ℕ) (x : A) : Block A n :=
  ⟨(atom x, clip n x), (synth_atom n x).symm⟩

lemma mark_norm (n : ℕ) (x : A) : ‖mark n x‖ ≤ max 1 ‖x‖ := by
  change ‖(atom x, clip n x)‖ ≤ _
  rw [Prod.norm_def, atom_norm]
  exact max_le_max le_rfl (clip_le' _ _)

lemma mark_dist (n : ℕ) {x y : A} (hx : ‖x‖ ≤ n) (hy : ‖y‖ ≤ n) :
    ‖mark n x - mark n y‖ ≤ ‖x-y‖ + 2 := by
  change ‖(atom x, clip n x) - (atom y, clip n y)‖ ≤ _
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  change max ‖atom x - atom y‖ ‖clip n x - clip n y‖ ≤ _
  rw [clip, clip, if_pos hx, if_pos hy]
  exact max_le ((norm_sub_le _ _).trans (by
    rw [atom_norm, atom_norm]; linarith [norm_nonneg (x-y)])) (by linarith)

end Coarse
