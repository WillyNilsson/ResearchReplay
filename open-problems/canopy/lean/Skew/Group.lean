import Skew.Tree
import Skew.Mean

/-!
The group of permutations of ℤ × Word which fix every point on all
sufficiently high fibers. It carries the pointwise topology.
-/

namespace Skew
noncomputable section
open Filter Topology

structure Vertex where
  height : ℤ
  word : Word

instance : TopologicalSpace Vertex := ⊥
instance : DiscreteTopology Vertex := ⟨rfl⟩

def perms : Subgroup (Equiv.Perm Vertex) where
  carrier := {g | ∃ n : ℤ, ∀ x : Vertex, n ≤ x.height → g x = x}
  one_mem' := ⟨0,fun _ _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨k,hk⟩ ⟨l,hl⟩
    refine ⟨max k l,fun x hx => ?_⟩
    rw [Equiv.Perm.mul_apply,hl x (max_le_iff.mp hx).2,hk x (max_le_iff.mp hx).1]
  inv_mem' := by
    rintro a ⟨k,hk⟩
    refine ⟨k,fun x hx => ?_⟩
    exact (Equiv.symm_apply_eq _).mpr (hk x hx).symm

abbrev G := ↥perms

def ev (g : G) (x : Vertex) : Vertex := g.val x

@[simp] lemma ev_one (x : Vertex) : ev 1 x = x := rfl
@[simp] lemma ev_mul (g h : G) (x : Vertex) : ev (g*h) x = ev g (ev h x) := rfl

@[simp] lemma ev_inv (g : G) (x : Vertex) : ev g⁻¹ (ev g x) = x := by
  rw [← ev_mul,inv_mul_cancel,ev_one]

@[simp] lemma ev_mul_inv (g : G) (x : Vertex) : ev g (ev g⁻¹ x) = x := by
  rw [← ev_mul,mul_inv_cancel,ev_one]

instance : TopologicalSpace G :=
  TopologicalSpace.induced ev inferInstance

lemma embedding : IsEmbedding ev where
  eq_induced := rfl
  injective := by
    intro a b h
    exact Subtype.ext (Equiv.Perm.ext (congrFun h))

instance : T2Space G := embedding.t2Space

lemma converges {ι : Type} {p : ι → G} {l : Filter ι} {g : G} :
    Tendsto p l (𝓝 g) ↔ ∀ x, ∀ᶠ i in l, ev (p i) x = ev g x := by
  rw [embedding.isInducing.tendsto_nhds_iff,tendsto_pi_nhds]
  simp only [nhds_discrete, tendsto_pure, Function.comp_apply]

instance : IsTopologicalGroup G where
  continuous_mul := by
    rw [continuous_iff_continuousAt]
    intro p
    apply converges.mpr
    intro x
    filter_upwards [converges.mp (continuous_fst.tendsto p) (ev p.2 x),
      converges.mp (continuous_snd.tendsto p) x] with q h1 h2
    simpa only [ev_mul, h2] using h1
  continuous_inv := by
    rw [continuous_iff_continuousAt]
    intro g
    apply converges.mpr
    intro x
    filter_upwards [converges.mp (tendsto_id : Tendsto (fun z : G => z) (𝓝 g) (𝓝 g)) (ev g⁻¹ x)] with h hh
    change ev h (ev g⁻¹ x) = ev g (ev g⁻¹ x) at hh
    rw [ev_mul_inv] at hh
    conv_lhs => arg 2; rw [← hh]
    rw [ev_inv]


private def mirror (n : ℕ) (x : Vertex) : Vertex :=
  if -(n : ℤ) ≤ x.height ∧ x.height ≤ 3 * n then
    ⟨2 * n - x.height, x.word⟩
  else x

private lemma mirror_twice (n : ℕ) (x : Vertex) : mirror n (mirror n x) = x := by
  by_cases h : -(n : ℤ) ≤ x.height ∧ x.height ≤ 3 * n
  · have h' : -(n : ℤ) ≤ 2 * n - x.height ∧ 2 * n - x.height ≤ 3 * n := by omega
    simp [mirror,h,h']
  · simp [mirror,h]

def push (n : ℕ) : G := by
  let e : Equiv.Perm Vertex := ⟨mirror n,mirror n,mirror_twice n,mirror_twice n⟩
  refine ⟨e, 3 * n + 1, ?_⟩
  intro x hx
  change mirror n x = x
  exact if_neg (by omega)

theorem skew : SkewAmenable G := by
  apply skew_of_conjugate push
  intro g
  obtain ⟨k,hk⟩ := g.property
  apply converges.mpr
  intro x
  filter_upwards [eventually_ge_atTop (x.height.natAbs + k.natAbs)] with n hn
  have hh : k ≤ (ev (push n) x).height := by
    change k ≤ (mirror n x).height
    have hh : -(n : ℤ) ≤ x.height ∧ x.height ≤ 3 * n := by omega
    rw [mirror, if_pos hh]
    simp only
    omega
  have hfix : ev g (ev (push n) x) = ev (push n) x := hk _ hh
  rw [ev_mul,ev_mul,hfix,ev_inv,ev_one]

end
end Skew
