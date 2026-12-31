import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Module: FreeIntegralPair

The algebraic "dual lattice" step from the end of the proof of the main
theorem. The plus and minus factors are written `Ap, Am, Tp, Tm`, the
isomorphisms `ip, im`, and the lattices `Up, Um, Vp, Vm`. These stand for
`A₊, A₋, T₊, T₋`, `i₊, i₋` and `U₊, U₋, V₊, V₋`.

If `ip` identifies the plus lattices `Up, Vp`, then `im` identifies the minus
lattices `Um, Vm`. This holds when `ip, im` preserve the pairings and each
minus lattice is exactly the integral dual of the corresponding plus lattice.
The integral dual is the set of vectors that pair into `R` with every point of
the plus lattice.

The geometric input is isolated as explicit hypotheses:
* the surjectivity of `s` and `d_h` onto the integral lattices, stated as
  range equalities;
* the factorization `s = i ∘ d_h`;
* integral duality.
-/

namespace FreeIntegralPair

variable {Ap Am Tp Tm K : Type*}
  [AddCommGroup Ap] [AddCommGroup Am] [AddCommGroup Tp] [AddCommGroup Tm]
  [AddCommGroup K]

/-- Duality step: if `ip` identifies `Up` with `Vp`, then `im` identifies `Um`
with `Vm`. This assumes each minus lattice is the integral dual of its plus
lattice and that `ip, im` preserve the pairings. -/
theorem minus_of_plus (R : AddSubgroup K)
    (pA : Am →+ Ap →+ K) (pT : Tm →+ Tp →+ K)
    (ip : Ap ≃+ Tp) (im : Am ≃+ Tm)
    (hpres : ∀ a b, pT (im a) (ip b) = pA a b)
    (Up : AddSubgroup Ap) (Um : AddSubgroup Am)
    (Vp : AddSubgroup Tp) (Vm : AddSubgroup Tm)
    (hU : ∀ a, a ∈ Um ↔ ∀ b ∈ Up, pA a b ∈ R)
    (hV : ∀ x, x ∈ Vm ↔ ∀ c ∈ Vp, pT x c ∈ R)
    (hplus : ∀ b, ip b ∈ Vp ↔ b ∈ Up) :
    ∀ a, im a ∈ Vm ↔ a ∈ Um := by
  intro a
  rw [hV (im a), hU a]
  constructor
  · intro h b hb
    have := h (ip b) ((hplus b).2 hb)
    rwa [hpres] at this
  · intro h c hc
    have hb : ip.symm c ∈ Up :=
      (hplus _).1 (by rw [AddEquiv.apply_symm_apply]; exact hc)
    have := h _ hb
    rwa [← hpres, AddEquiv.apply_symm_apply] at this

/-- Plus factor: from `s = ip ∘ d`, `range s = Vp` and `range d = Up`, where
`s` and `d` are defined on a common test set `D`, the map `ip` identifies
`Up` with `Vp`. -/
theorem plus_of_factor {D : Type*}
    (ip : Ap ≃+ Tp) (Up : AddSubgroup Ap) (Vp : AddSubgroup Tp)
    (s : D → Tp) (d : D → Ap)
    (hsd : ∀ x, s x = ip (d x))
    (hs : Set.range s = (Vp : Set Tp))
    (hd : Set.range d = (Up : Set Ap)) :
    ∀ b, ip b ∈ Vp ↔ b ∈ Up := by
  intro b
  constructor
  · intro hb
    have hb' : ip b ∈ Set.range s := by
      rw [hs]; exact hb
    obtain ⟨x, hx⟩ := hb'
    have hbx : b = d x := by
      apply ip.injective
      rw [← hx, hsd]
    have : d x ∈ Set.range d := ⟨x, rfl⟩
    rw [hd] at this
    rw [hbx]; exact this
  · intro hb
    have hb' : b ∈ Set.range d := by
      rw [hd]; exact hb
    obtain ⟨x, rfl⟩ := hb'
    have : s x ∈ Set.range s := ⟨x, rfl⟩
    rw [hs, hsd] at this
    exact this

/-- Combined result: from the factorization `s = ip ∘ d` with
`range s = Vp` and `range d = Up`, together with integral duality on both
sides and preservation of the pairings, `im` identifies `Um` with `Vm`. The
conclusion is given both pointwise and as an equality of subgroups. No
integrality of `im` is assumed. -/
theorem combined {D : Type*} (R : AddSubgroup K)
    (pA : Am →+ Ap →+ K) (pT : Tm →+ Tp →+ K)
    (ip : Ap ≃+ Tp) (im : Am ≃+ Tm)
    (hpres : ∀ a b, pT (im a) (ip b) = pA a b)
    (Up : AddSubgroup Ap) (Um : AddSubgroup Am)
    (Vp : AddSubgroup Tp) (Vm : AddSubgroup Tm)
    (hU : ∀ a, a ∈ Um ↔ ∀ b ∈ Up, pA a b ∈ R)
    (hV : ∀ x, x ∈ Vm ↔ ∀ c ∈ Vp, pT x c ∈ R)
    (s : D → Tp) (d : D → Ap)
    (hsd : ∀ x, s x = ip (d x))
    (hs : Set.range s = (Vp : Set Tp))
    (hd : Set.range d = (Up : Set Ap)) :
    (∀ b, ip b ∈ Vp ↔ b ∈ Up) ∧ (∀ a, im a ∈ Vm ↔ a ∈ Um) ∧
      Um.map im.toAddMonoidHom = Vm := by
  have hplus := plus_of_factor ip Up Vp s d hsd hs hd
  have hminus := minus_of_plus R pA pT ip im hpres Up Um Vp Vm hU hV hplus
  refine ⟨hplus, hminus, ?_⟩
  ext y
  rw [AddSubgroup.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (hminus a).2 ha
  · intro hy
    refine ⟨im.symm y, (hminus _).1 ?_, ?_⟩
    · rw [AddEquiv.apply_symm_apply]; exact hy
    · show im (im.symm y) = y
      exact AddEquiv.apply_symm_apply im y

end FreeIntegralPair

#print axioms FreeIntegralPair.minus_of_plus
#print axioms FreeIntegralPair.plus_of_factor
#print axioms FreeIntegralPair.combined
