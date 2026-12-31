module

public import Nilsson.TargetModel

/-!
The number of coordinates in the ordered prescription is twice
the binary dimension of the two-torsion in the requested group.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Selmer

abbrev Killed (G : Type) [AddCommGroup G] := {x : G // (2 : ℕ) • x = 0}

def width (G : Type) [AddCommGroup G] : ℕ := 2 * Nat.log 2 (Nat.card (Killed G))

theorem killed_zmod (d : ℕ) : Nat.card (Killed (ZMod (2^(d+1)))) = 2 := by
  let a := 2^d
  let x : ZMod (2^(d+1)) := a
  have ha : 0 < a := by unfold a; positivity
  have hp : 2^(d+1) = a+a := by rw [pow_succ,Nat.mul_two]
  have hx : x.val = a := by
    unfold x
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have he : x ≠ 0 := by
    intro h
    rw [h,ZMod.val_zero] at hx
    omega
  have hk : (2 : ℕ) • x = 0 := by
    rw [two_smul,show x = (a : ZMod (2^(d+1))) from rfl,← Nat.cast_add]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_of_eq hp)
  let f : Bool → Killed (ZMod (2^(d+1)))
    | false => ⟨0,smul_zero _⟩
    | true => ⟨x,hk⟩
  have hi : Function.Injective f := by
    rintro (_|_) (_|_) h
    · rfl
    · exact False.elim (he (congrArg Subtype.val h).symm)
    · exact False.elim (he (congrArg Subtype.val h))
    · rfl
  have hs : Function.Surjective f := by
    rintro ⟨y,hy⟩
    rw [two_smul] at hy
    have hu := congrArg ZMod.val hy
    rw [ZMod.val_zero] at hu
    rcases lt_or_ge (y.val+y.val) (2^(d+1)) with hlt | hge
    · rw [ZMod.val_add_of_lt hlt] at hu
      refine ⟨false,Subtype.ext (ZMod.val_injective _ ?_)⟩
      change ZMod.val (0 : ZMod (2^(d+1))) = y.val
      rw [ZMod.val_zero]
      omega
    rw [ZMod.val_add_of_le hge] at hu
    refine ⟨true,Subtype.ext (ZMod.val_injective _ ?_)⟩
    change x.val = y.val
    omega
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).symm.trans (by simp)

theorem killed_product {ι : Type} [Fintype ι] (d : ι → ℕ) :
    Nat.card (Killed (∀ i, ZMod (2^(d i+1)))) = 2^Fintype.card ι := by
  let e : Killed (∀ i, ZMod (2^(d i+1))) ≃ ∀ i, Killed (ZMod (2^(d i+1))) :=
    (Equiv.subtypeEquivRight (fun _ => funext_iff)).trans
      (Equiv.subtypePiEquivPi (p := fun i (x : ZMod (2^(d i+1))) => (2 : ℕ) • x = 0))
  rw [Nat.card_congr e,Nat.card_pi]
  simp only [killed_zmod,Finset.prod_const,Finset.card_univ]

attribute [local instance] Model.ord Model.fin

variable {G : Type} [AddCommGroup G] {q : ℕ}

theorem Model.card (T : Model G q) : Fintype.card T.I = width G := by
  let P := T.plan
  let J := {i // i < P.mate i}
  let J' := {i // ¬ i < P.mate i}
  let swap : T.I ≃ T.I := ⟨P.mate,P.mate,P.swap,P.swap⟩
  have hi (i : T.I) : i < P.mate i ↔ ¬ swap i < P.mate (swap i) := by
    change _ ↔ ¬ P.mate i < P.mate (P.mate i)
    rw [P.swap,not_lt]
    exact ⟨fun h => h.le,fun h => h.lt_of_ne (P.distinct i).symm⟩
  let e : J ≃ J' := Equiv.subtypeEquiv swap hi
  let f : Killed P.Target ≃ Killed G := Equiv.subtypeEquiv T.target.toEquiv fun x => by
    change (2 : ℕ) • x = 0 ↔ (2 : ℕ) • T.target x = 0
    rw [← map_nsmul,← map_zero T.target,T.target.injective.eq_iff]
  have hc : Nat.card (Killed G) = 2^Fintype.card J :=
    (Nat.card_congr f).symm.trans (killed_product (fun i : J => P.d i))
  rw [width,hc,Nat.log_pow (by decide : 1 < 2),Nat.two_mul]
  exact (Fintype.card_congr (Equiv.sumCompl (fun i => i < P.mate i))).symm.trans
    ((Fintype.card_sum).trans (congrArg _ (Fintype.card_congr e).symm))


variable {ι κ : Type} [LinearOrder ι] [LinearOrder κ]

def Plan.rename (P : Plan ι q) (e : κ ≃o ι) : Plan κ q where
  d := fun k => P.d (e k)
  bound := fun _ => P.bound _
  sorted := P.sorted.comp e.monotone
  mate := fun k => e.symm (P.mate (e k))
  swap := fun _ => by simp [P.swap]
  distinct := fun k h => P.distinct (e k) (by simpa using congrArg e h)
  same := fun _ => by simp [P.same]

def Plan.renameTarget (P : Plan ι q) (e : κ ≃o ι) : (P.rename e).Target ≃+ P.Target :=
  let f : {k // k < (P.rename e).mate k} ≃ {i // i < P.mate i} :=
    Equiv.subtypeEquiv e.toEquiv fun k => by
      change k < e.symm (P.mate (e k)) ↔ e k < P.mate (e k)
      rw [← e.lt_iff_lt,e.apply_symm_apply]
  let g : P.Target ≃+ (P.rename e).Target :=
    { toEquiv := (Equiv.piCongrLeft (fun i : {i // i < P.mate i} => ZMod (2^(P.d i.val+1))) f).symm
      map_add' := fun _ _ => rfl }
  g.symm

theorem plan_exists (G : Type) [AddCommGroup G] [Finite G] (q : ℕ)
    (h : ∀ x : G, (2^q : ℕ) • x = 0) :
    ∃ P : Plan (Fin (width G)) q, Nonempty (P.Target ≃+ G) := by
  obtain ⟨T⟩ := model_exists G q h
  let e := Fintype.orderIsoFinOfCardEq T.I T.card
  exact ⟨T.plan.rename e,⟨(T.plan.renameTarget e).trans T.target⟩⟩

end Nilsson.Selmer
