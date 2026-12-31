module

public import Nilsson.BitCubic
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.AdjoinRoot

/-! Every monic irreducible cubic over the base field occurs
in the fixed degree-three extension used by the count. -/

@[expose] public section
noncomputable section
namespace Nilsson.Bit
open Module Polynomial
open scoped Classical

variable {k E : Type*} [Field k] [Field E] [Algebra k E] [Finite E]

theorem label_exists (d : finrank k E = 3) (t : k) (p : k[X]) (hp : p.Monic)
    (hi : Irreducible p) (hd : p.natDegree = 3) :
    ∃ s : Labels k E, s.1 = t ∧ minpoly k s.2.val = p := by
  have : Fact (Irreducible p) := ⟨hi⟩
  have hu : finrank k (AdjoinRoot p) ∣ finrank k E := by
    rw [d,(AdjoinRoot.powerBasis hp.ne_zero).finrank,AdjoinRoot.powerBasis_dim,hd]
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hu
  let c := f (AdjoinRoot.root p)
  have hc : minpoly k c = p := by
    rw [show c = f _ from rfl,minpoly.algHom_eq _ f.injective,AdjoinRoot.minpoly_root hp.ne_zero,
      hp.leadingCoeff,inv_one,map_one,mul_one]
  have hn : c ∉ Set.range (algebraMap k E) := by
    rintro ⟨a,ha⟩
    rw [← ha,minpoly.eq_X_sub_C] at hc
    rw [← hc,natDegree_X_sub_C] at hd
    contradiction
  exact ⟨(t,⟨c,hn⟩),rfl,hc⟩

end Nilsson.Bit
end
