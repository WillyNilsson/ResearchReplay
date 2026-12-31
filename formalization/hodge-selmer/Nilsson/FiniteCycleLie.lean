module

public import Nilsson.FiniteCycleBracket

/-!
# Propagating the classical Lie generators by translates

If V has more than half the dimension of E, every translate gV
meets V nontrivially. Irreducibility of the small group on V
propagates the intersection to all of V. Irreducibility of G then
propagates the second argument to E. This proves the Lie algebra
part without a classification of simple ideals.
-/

@[expose] public section
noncomputable section
namespace Nilsson.FiniteCycle

open Module

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

def Simple (G : Subgroup (E ≃ₗ[K] E)) (V : Submodule K E) : Prop :=
  ∀ W ≤ V, (∀ g ∈ G, ∀ x ∈ W, g x ∈ W) → W = ⊥ ∨ W = V

theorem overlap [FiniteDimensional K E] (V : Submodule K E)
    (size : finrank K E < 2 * finrank K V) (g : E ≃ₗ[K] E) :
    ∃ x ∈ V, g x ∈ V ∧ g x ≠ 0 := by
  let W := V.map g.toLinearMap
  have hw : finrank K W = finrank K V := g.finrank_map_eq V
  have hn : V ⊓ W ≠ ⊥ := by
    intro he
    have hc := V.finrank_sup_add_finrank_inf_eq W
    rw [he,finrank_bot] at hc
    have hb := (V ⊔ W).finrank_le
    omega
  by_contra! h
  apply hn
  apply eq_bot_iff.mpr
  rintro _ ⟨hv,⟨x,hx,rfl⟩⟩
  rw [Submodule.mem_bot]
  exact h x hx hv

/-- L represents the operators on E with a lift through the Lie
algebra of G having zero action on Q. -/
structure ClassicalData (P : Pairing K E) (V : Submodule K E)
    (G H : Subgroup (E ≃ₗ[K] E)) (L : Submodule K (End K E)) : Prop where
  subgroup : H ≤ G
  moves : ∀ h ∈ H, ∀ y, h y - y ∈ V
  small : Simple H V
  large : Simple G ⊤
  isometry : ∀ g ∈ G, ∀ x y, P.B (g x) (g y) = P.B x y
  normal : ∀ g ∈ G, ∀ A ∈ L, g.toLinearMap.comp (A.comp g.symm.toLinearMap) ∈ L
  closed : ∀ A ∈ L, ∀ B ∈ L, A*B-B*A ∈ L
  initial : ∀ x ∈ V, ∀ y ∈ V, P.D x y ∈ L
  entry : ∃ x ∈ V, ∃ z ∈ V, P.B x z ≠ 0

namespace ClassicalData

variable {P : Pairing K E} {V : Submodule K E} {G H : Subgroup (E ≃ₗ[K] E)}
    {L : Submodule K (End K E)} (A : ClassicalData P V G H L)

include A in
theorem move (g : E ≃ₗ[K] E) (hg : g ∈ G) {x y : E} (h : P.D x y ∈ L) :
    P.D (g x) (g y) ∈ L := by
  have he : P.D (g x) (g y) = g.toLinearMap.comp ((P.D x y).comp g.symm.toLinearMap) := by
    apply LinearMap.ext
    intro w
    obtain ⟨z,rfl⟩ := g.surjective w
    change P.D (g x) (g y) (g z) = g (P.D x y (g.symm (g z)))
    rw [g.symm_apply_apply,P.apply,P.apply,A.isometry g hg,A.isometry g hg,
      map_sub,map_smul,map_smul]
  rw [he]
  exact A.normal _ hg _ h

variable [FiniteDimensional K E] (size : finrank K E < 2 * finrank K V)

include A size in
theorem translate (g : E ≃ₗ[K] E) (hg : g ∈ G) (v : E) (hv : v ∈ V) :
    ∀ x ∈ V, P.D x (g v) ∈ L := by
  let W : Submodule K E := {
    carrier := {x | x ∈ V ∧ P.D x (g v) ∈ L}
    zero_mem' := ⟨V.zero_mem, by rw [← zero_smul K (0:E),P.left_smul,zero_smul]; exact L.zero_mem⟩
    add_mem' := by
      intro x y hx hy
      exact ⟨V.add_mem hx.1 hy.1,by
        rw [(P.left (g v)).map_add x y]
        exact L.add_mem hx.2 hy.2⟩
    smul_mem' := by
      intro c x hx
      exact ⟨V.smul_mem c hx.1,by rw [P.left_smul]; exact L.smul_mem c hx.2⟩ }
  have stable (h : E ≃ₗ[K] E) (hh : h ∈ H) (x : E) (hx : x ∈ W) : h x ∈ W := by
    have hm : h x ∈ V := by
      simpa using V.add_mem (A.moves h hh x) hx.1
    refine ⟨hm,?_⟩
    have ht := L.sub_mem (A.move h (A.subgroup hh) hx.2)
      (A.initial _ hm _ (A.moves h hh (g v)))
    have hd : P.D (h x) (h (g v) - g v) = P.D (h x) (h (g v)) - P.D (h x) (g v) := by
      ext z
      simp only [P.apply,map_sub,LinearMap.sub_apply,sub_smul,smul_sub]
      abel
    rw [hd,sub_sub_cancel] at ht
    exact ht
  have hn : W ≠ ⊥ := by
    obtain ⟨x,hx,hgx,hne⟩ := overlap V size g
    have hw : g x ∈ W := ⟨hgx,A.move g hg (A.initial _ hx _ hv)⟩
    exact fun e => hne (by rw [e,Submodule.mem_bot] at hw; exact hw)
  have he := (A.small W (fun _ hx => hx.1) stable).resolve_left hn
  intro x hx
  exact (show x ∈ W by rw [he]; exact hx).2

include A size in
theorem lie : ∀ x y, P.D x y ∈ L := by
  let W : Submodule K E := {
    carrier := {v | ∀ g ∈ G, ∀ x ∈ V, P.D x (g v) ∈ L}
    zero_mem' := by
      intro g hg x hx
      rw [map_zero,← zero_smul K (0:E),(P.right x).map_smul,zero_smul]
      exact L.zero_mem
    add_mem' := by
      intro v w hv hw g hg x hx
      rw [map_add,(P.right x).map_add]
      exact L.add_mem (hv _ hg _ hx) (hw _ hg _ hx)
    smul_mem' := by
      intro c v hv g hg x hx
      rw [map_smul,(P.right x).map_smul]
      exact L.smul_mem _ (hv _ hg _ hx) }
  have hn : W ≠ ⊥ := by
    obtain ⟨x,hx,z,hz,hb⟩ := A.entry
    have hw : x ∈ W := fun g hg => A.translate size g hg x hx
    intro h
    rw [h,Submodule.mem_bot] at hw
    exact hb (by rw [hw,map_zero,LinearMap.zero_apply])
  have stable (g) (hg : g ∈ G) (v) (hv : v ∈ W) : g v ∈ W :=
    fun k hk => hv (k*g) (G.mul_mem hk hg)
  have he := (A.large W le_top stable).resolve_left hn
  apply P.full L A.closed _ A.entry
  intro x hx y
  have hy : y ∈ W := by rw [he]; trivial
  exact hy 1 G.one_mem x hx

end ClassicalData
end Nilsson.FiniteCycle

#print axioms Nilsson.FiniteCycle.ClassicalData.translate
#print axioms Nilsson.FiniteCycle.ClassicalData.lie
