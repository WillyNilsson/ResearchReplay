module

public import Nilsson.AllRanksProbability

/-!
# All independent-tuple moments of the kernel

Mark a frame in the kernel of a uniform map, then prescribe arbitrary
values on the frame. Linear extension gives a bijection. The d=0
specialization checks normalization of the exact probability law.
-/

@[expose] public section
noncomputable section

namespace Nilsson.AllRanks
open LinearMap Module Finset

variable (k E V W : Type*) [Field k]
  [AddCommGroup E] [Module k E] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

abbrev Flags := {p : (V →ₗ[k] W) × Injections k E V // ∀ t, p.1 (p.2.val t) = 0}

def flagEquiv : (Σ f : V →ₗ[k] W, Injections k E (ker f)) ≃ Flags k E V W where
  toFun p := ⟨(p.1,⟨(ker p.1).subtype.comp p.2.val,Subtype.val_injective.comp p.2.property⟩),
    fun t => mem_ker.mp (p.2.val t).property⟩
  invFun p := ⟨p.val.1,⟨p.val.2.val.codRestrict (ker p.val.1)
    (fun t => mem_ker.mpr (p.property t)),
    fun _ _ he => p.val.2.property (congrArg Subtype.val he)⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem flag_bijection :
    Nonempty ((Flags k E V W × (E →ₗ[k] W)) ≃ ((V →ₗ[k] W) × Injections k E V)) := by
  have hs (i : Injections k E V) : ∃ s : V →ₗ[k] E, ∀ t, s (i.val t) = t := by
    obtain ⟨s,h⟩ := i.val.exists_leftInverse_of_injective (ker_eq_bot.mpr i.property)
    exact ⟨s,fun t => DFunLike.congr_fun h t⟩
  choose s hs using hs
  let extend (i : Injections k E V) (b : E →ₗ[k] W) := b.comp (s i)
  have he (i : Injections k E V) (b : E →ₗ[k] W) (x : E) :
      extend i b (i.val x) = b x := by unfold extend; rw [comp_apply,hs]
  refine ⟨{
    toFun := fun p => (p.1.val.1 + extend p.1.val.2 p.2,p.1.val.2)
    invFun := fun p => (⟨(p.1 - extend p.2 (p.1.comp p.2.val),p.2),
      fun t => by simp only [LinearMap.sub_apply,he,comp_apply,sub_self]⟩,p.1.comp p.2.val)
    left_inv := ?_
    right_inv := ?_ }⟩
  · rintro ⟨⟨⟨f,i⟩,hf⟩,b⟩
    change ∀ t, f (i.val t) = 0 at hf
    have hh : (f + extend i b).comp i.val = b := by
      ext t
      rw [comp_apply,LinearMap.add_apply,hf,zero_add,he]
    exact Prod.ext (Subtype.ext (Prod.ext (by
      change f + extend i b - extend i ((f + extend i b).comp i.val) = f
      rw [hh,add_sub_cancel_right]) rfl)) hh
  · intro p
    exact Prod.ext (sub_add_cancel _ _) rfl

variable [Finite k] [Finite E] [Finite V] [Finite W]

omit [Finite W] in
theorem flag_count [Fintype (V →ₗ[k] W)] :
    Nat.card (Flags k E V W) =
      ∑ f : V →ₗ[k] W, ways (Nat.card k) (finrank k (ker f)) (finrank k E) := by
  let h (f : V →ₗ[k] W) := finite_maps k E (ker f)
  rw [← Nat.card_congr (flagEquiv k E V W), Nat.card_sigma]
  exact sum_congr rfl fun f _ => injections_count _ _ _

theorem frame_moment [Fintype (V →ₗ[k] W)] (d : ℕ) :
    (∑ f : V →ₗ[k] W, ways (Nat.card k) (finrank k (ker f)) d) *
      Nat.card k ^ (d * finrank k W) =
      Nat.card (V →ₗ[k] W) * ways (Nat.card k) (finrank k V) d := by
  obtain ⟨e⟩ := flag_bijection k (Fin d → k) V W
  have H := Nat.card_congr e
  rw [Nat.card_prod,Nat.card_prod,flag_count,uniform_map_count k (Fin d → k) W,
    injections_count,finrank_pi,Fintype.card_fin] at H
  exact H

end Nilsson.AllRanks
end
