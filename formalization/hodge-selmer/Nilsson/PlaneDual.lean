module

public import Nilsson.PlaneCyclic

/-!
Perfect duality for a product of cyclic factors via evaluation at
the distinguished generators. Comparison under additive equivalences.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Symplectic

open scoped Classical

variable {G H C : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup C]

section

variable {ι : Type} [Fintype ι] {m : ι → ℕ}

abbrev Cycles (m : ι → ℕ) := ∀ i, ZMod (m i)

def dot (s : ∀ i, ZMod (m i) →+ C) : Cycles m →+ Cycles m →+ C :=
  AddMonoidHom.mk' (fun x =>
    AddMonoidHom.mk' (fun y => ∑ i, s i (x i * y i)) (by
      intro y z
      simp only [Pi.add_apply,mul_add,map_add,Finset.sum_add_distrib]))
    (by
      intro x y
      apply AddMonoidHom.ext
      intro z
      change ∑ i, s i ((x i + y i) * z i) =
        (∑ i, s i (x i * z i)) + ∑ i, s i (y i * z i)
      simp only [add_mul,map_add,Finset.sum_add_distrib])

theorem dot_single (s : ∀ i, ZMod (m i) →+ C) (x : Cycles m) (i : ι) (a : ZMod (m i)) :
    dot s x (Pi.single i a) = s i (x i * a) := by
  change ∑ j, s j (x j * (Pi.single i a : Cycles m) j) = _
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,mul_zero,map_zero]
  · simp

theorem dot_injective (s : ∀ i, ZMod (m i) →+ C)
    (inj : ∀ i, Function.Injective (s i)) : Function.Injective (dot s) := by
  intro x y h
  funext i
  have he := DFunLike.congr_fun h (Pi.single i 1)
  simp only [dot_single,mul_one] at he
  exact inj i he

variable [∀ i, NeZero (m i)]

theorem dot_surjective (s : ∀ i, ZMod (m i) →+ C)
    (onto : ∀ i x, m i • x = 0 → ∃ t, s i t = x) : Function.Surjective (dot s) := by
  intro f
  let g (i : ι) : ZMod (m i) →+ Cycles m :=
    AddMonoidHom.mk' (fun x : ZMod (m i) => (Pi.single i x : Cycles m)) (by
      intro x y
      exact Pi.single_add _ _ _)
  have he (i : ι) : ∃ t, s i t = f (g i 1) := by
    refine onto _ _ ?_
    rw [← map_nsmul,← map_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_self,map_zero,map_zero]
  choose t ht using he
  have h (i : ι) : (dot s t).comp (g i) = f.comp (g i) := by
    apply hom_ext
    change dot s t (Pi.single i 1) = f (g i 1)
    rw [dot_single,mul_one,ht]
  refine ⟨t,AddMonoidHom.ext fun x => ?_⟩
  have hs : ∑ i, g i (x i) = x := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · exact Pi.single_eq_same _ _
    · intro i _ hi
      exact Pi.single_eq_of_ne (Ne.symm hi) _
    · simp
  rw [← hs,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => DFunLike.congr_fun (h i) (x i)

end

def pull (e : H →+ G) (b : G →+ G →+ C) : H →+ H →+ C :=
  AddMonoidHom.mk' (fun x => (b (e x)).comp e) (by
    intro x y
    apply AddMonoidHom.ext
    intro z
    simp only [map_add,AddMonoidHom.comp_apply,AddMonoidHom.add_apply])

theorem pull_apply (e : H →+ G) (b : G →+ G →+ C) (x y : H) :
    pull e b x y = b (e x) (e y) := rfl

theorem pull_injective (e : H ≃+ G) (b : G →+ G →+ C)
    (h : Function.Injective b) : Function.Injective (pull e.toAddMonoidHom b) := by
  intro x y hxy
  apply e.injective
  apply h
  apply AddMonoidHom.ext
  intro z
  obtain ⟨t,rfl⟩ := e.surjective z
  exact DFunLike.congr_fun hxy t

theorem pull_surjective (e : H ≃+ G) (b : G →+ G →+ C)
    (h : Function.Surjective b) : Function.Surjective (pull e.toAddMonoidHom b) := by
  intro f
  obtain ⟨x,hx⟩ := h (f.comp e.symm.toAddMonoidHom)
  refine ⟨e.symm x,AddMonoidHom.ext fun y => ?_⟩
  change b (e (e.symm x)) (e y) = f y
  rw [e.apply_symm_apply,hx]
  exact congrArg f (e.symm_apply_apply _)


structure SelfDual (H C : Type) [AddCommGroup H] [AddCommGroup C] where
  D : H →+ H →+ C
  iso : Function.Bijective D
  symm : ∀ x y, D x y = D y x

theorem dual_exists (H : Type) [AddCommGroup H] [Finite H] (q : ℕ)
    (killed : ∀ x : H, (2^q : ℕ) • x = 0) : Nonempty (SelfDual H (ZMod (2^q))) := by
  obtain ⟨ι,fi,d,hd,⟨e⟩⟩ := Selmer.cyclic_powers H q killed
  let m := fun i => 2^(d i+1)
  have he (i : ι) := std (m i) (2^q) (pow_dvd_pow _ (hd i))
  choose s hs hsur using he
  let f := e.symm
  let b := dot s
  refine ⟨⟨pull f.toAddMonoidHom b,⟨pull_injective f b (dot_injective s hs),
    pull_surjective f b (dot_surjective s hsur)⟩,fun x y => ?_⟩⟩
  change ∑ i, s i (f x i * f y i) = ∑ i, s i (f y i * f x i)
  exact Finset.sum_congr rfl fun i _ => congrArg (s i) (mul_comm _ _)

structure Perfect (H C : Type) [AddCommGroup H] [AddCommGroup C] where
  B : H →+ H →+ C
  alt : ∀ x, B x x = 0
  iso : Function.Bijective B

theorem Perfect.skew (P : Perfect H C) (x y : H) : P.B x y = -P.B y x := by
  have he := P.alt (x+y)
  simp only [map_add,AddMonoidHom.add_apply,P.alt,zero_add,add_zero] at he
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans he)

def Perfect.rebase (P : Perfect G C) (e : H ≃+ G) : Perfect H C :=
  ⟨pull e.toAddMonoidHom P.B,fun x => P.alt (e x),
    ⟨pull_injective e P.B P.iso.1,pull_surjective e P.B P.iso.2⟩⟩

theorem Perfect.factor [Finite H] (P : Perfect H C) {q : ℕ}
    (killed : ∀ x : H, (2^q : ℕ) • x = 0)
    (j : ZMod (2^q) →+ C) (hj : Function.Injective j) (f : H →+ C) :
    ∃ g : H →+ ZMod (2^q), j.comp g = f := by
  obtain ⟨T⟩ := dual_exists H q killed
  let b := AddEquiv.ofBijective P.B P.iso
  let m : H → H := fun x => b.symm (j.comp (T.D x))
  have hi : Function.Injective m := by
    intro x y he
    have hu := b.symm.injective he
    exact T.iso.1 (AddMonoidHom.ext fun t => hj (DFunLike.congr_fun hu t))
  obtain ⟨x,hx⟩ := Finite.injective_iff_surjective.mp hi (b.symm f)
  exact ⟨T.D x,b.symm.injective hx⟩

end Nilsson.Symplectic
