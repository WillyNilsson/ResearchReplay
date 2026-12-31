module

public import Nilsson.Joint
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
Constructing ordered pairs of cyclic factors from a finite abelian
group of bounded two-power exponent, as used in Theorem 14.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Selmer

theorem cyclic_powers (G : Type) [AddCommGroup G] [Finite G] (q : ℕ)
    (h : ∀ x : G, (2^q : ℕ) • x = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℕ), (∀ i, d i < q) ∧
      Nonempty ((∀ i, ZMod (2^(d i + 1))) ≃+ G) := by
  obtain ⟨ι,fi,n,hn,⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let f := e.trans (DirectSum.addEquivProd _)
  have he (i : ι) : ∃ d : ℕ, d < q ∧ 2^(d+1) = n i := by
    have hu := congrFun (congrArg f (h (f.symm 1))) i
    rw [map_nsmul,f.apply_symm_apply,map_zero,Pi.smul_apply,Pi.one_apply,
      Pi.zero_apply,nsmul_eq_mul,mul_one] at hu
    obtain ⟨k,hk,hk'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp hu)
    cases k with
    | zero => exact False.elim ((hn i).ne hk'.symm)
    | succ k => exact ⟨k,hk,hk'.symm⟩
  choose d hd heq using he
  refine ⟨ι,fi,d,hd,⟨(AddEquiv.piCongrRight ?_).trans f.symm⟩⟩
  exact fun i => (ZMod.ringEquivCongr (heq i)).toAddEquiv

structure Model (G : Type) [AddCommGroup G] (q : ℕ) where
  I : Type
  [ord : LinearOrder I]
  [fin : Fintype I]
  plan : Plan I q
  target : plan.Target ≃+ G

attribute [local instance] Model.ord Model.fin

theorem ordered_model {G ι : Type} [AddCommGroup G] [Fintype ι] {q : ℕ}
    (d : ι → ℕ) (hd : ∀ i, d i < q) (e : (∀ i, ZMod (2^(d i + 1))) ≃+ G) :
    Nonempty (Model G q) := by
  let enc := Fintype.equivFin ι
  let key : ι × Bool → ℕ ×ₗ (Fin (Fintype.card ι) ×ₗ Bool) :=
    fun p => toLex (d p.1,toLex (enc p.1,p.2))
  have hk : Function.Injective key := by
    intro x y he
    have he' : (enc x.1,x.2) = (enc y.1,y.2) := congrArg (fun z => ofLex (ofLex z).2) he
    have h₂ := congrArg Prod.snd he'
    exact Prod.ext (enc.injective (congrArg Prod.fst he')) h₂
  let : LinearOrder (ι × Bool) := LinearOrder.lift' key hk
  let P : Plan (ι × Bool) q :=
    { d := fun p => d p.1
      bound := fun _ => hd _
      sorted := by
        intro a b hab
        rcases Prod.Lex.toLex_le_toLex.mp (show key a ≤ key b from hab) with hlt | hEq
        · exact hlt.le
        exact hEq.1.le
      mate := fun p => (p.1,!p.2)
      swap := fun p => by simp
      distinct := by
        rintro ⟨x,(_|_)⟩ <;> simp
      same := fun _ => rfl }
  have before (i : ι) : (i,false) < P.mate (i,false) := by
    change key (i,false) < key (i,true)
    exact Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,
      Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,Bool.false_lt_true⟩)⟩)
  let eqv : ι ≃ {i // i < P.mate i} :=
    { toFun := fun i => ⟨(i,false),before i⟩
      invFun := fun p => p.val.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨i,(_|_)⟩,hi⟩
        · rfl
        exact False.elim ((before i).not_ge hi.le) }
  let g : P.Target ≃+ (∀ i, ZMod (2^(d i + 1))) :=
    { toEquiv := (Equiv.piCongrLeft (fun p => ZMod (2^(P.d p.val + 1))) eqv).symm
      map_add' := fun _ _ => rfl }
  exact ⟨{ I := ι × Bool, plan := P, target := g.trans e }⟩

theorem model_exists (G : Type) [AddCommGroup G] [Finite G] (q : ℕ)
    (h : ∀ x : G, (2^q : ℕ) • x = 0) : Nonempty (Model G q) := by
  obtain ⟨ι,_,d,hd,⟨e⟩⟩ := cyclic_powers G q h
  exact ordered_model d hd e

end Nilsson.Selmer
