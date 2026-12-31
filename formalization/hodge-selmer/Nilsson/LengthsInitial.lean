module

public import Nilsson.LengthsCriterion

/-!
Reduce joint support at every depth to the ordinary two-Selmer
support and arithmetic cochain pools on enough starting curves.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian

open Filter Selmer Obstruction Weighted Lengths

attribute [local instance] Scheme.finite Record.h Record.g Record.finite

variable {J : Type} [DecidableEq J] [Fintype J] [Nonempty J] (S : Scheme J) (T : ParityTest J)

def Switches :=
  ∀ b : J → ℕ, Holds S (fun t X => Dim X (b t)) ↔ T.compatible b

abbrev Starts (I : J → Type) [∀ t, Fintype (I t)] (h : ℕ) (x : ℝ) :=
  {y // ∀ t, Dim (S.A x y t) (Fintype.card (I t) + h)}

def Enrollment :=
  ∀ (I : J → Type) [∀ t, LinearOrder (I t)] [∀ t, Fintype (I t)] (L n : ℕ),
    ∃ h ≥ n, Even h ∧ ∃ (good : ∀ x, Starts S I h x → Prop)
      (B M : Type) (_ : Fintype B) (_ : DecidableEq B) (_ : Fintype M) (_ : Nonempty M)
      (r : ℕ) (K D : ℝ), 0 < r ∧ 0 < K ∧ 0 < D ∧
      (∀ᶠ x in atTop, (S.total (x*K) : ℝ) ≤ D * S.total x) ∧
      (∀ᶠ x in atTop, Nat.card (Starts S I h x) ≤ r * Nat.card {y // good x y}) ∧
      (∀ᶠ x in atTop, ∃ tw : {y // good x y} → M → Bits B → S.Y (x*K),
        (∀ m u, Function.Injective fun a => tw a m u) ∧
        (∀ a, Nonempty (RecordedPool I L h B M (fun m u => S.A (x*K) (tw a m u)))))

omit [DecidableEq J] [Fintype J] [Nonempty J] in
theorem compatible_padding {d c : J → ℕ} (hd : ∀ t, Even (d t))
    (h : ℕ) (hh : Even h) (hc : T.compatible c) :
    T.compatible (fun t => d t + c t + h) := by
  have two : (2 : F) = 0 := by decide
  have he (t : J) : (↑(d t + c t + h) : F) = ↑(c t) := by
    obtain ⟨x,hx⟩ := hd t
    obtain ⟨y,hy⟩ := hh
    rw [hx,hy,← two_mul,← two_mul]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,two,zero_mul,zero_add,add_zero]
  obtain ⟨δ,hδ,l,hs⟩ := hc
  exact ⟨δ,hδ,l,fun t => by simpa only [he] using hs t⟩

omit [Fintype J] [Nonempty J] in
theorem enroll (hs : Switches S T) (he : Enrollment S) : Realizations S T := by
  intro d c hd _ compat L
  refine ⟨L,le_rfl,?_⟩
  intro n
  let I := fun t => Extended (Fin (d t)) (c t)
  obtain ⟨h,hh,even,g,B,M,fb,db,fm,nm,r,K,D,hr,hk,hD,growth,frac,tw⟩ := he I L n
  have card (t : J) : Fintype.card (I t) = d t + c t := by
    exact (Fintype.card_congr (ofLex : I t ≃ (Fin (d t) ⊕ Fin (c t)))).trans
      (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin])
  have ht := compatible_padding T hd h even compat
  have ht' : T.compatible (fun t => Fintype.card (I t) + h) := by
    simp_rw [card]
    exact ht
  have hp := (hs _).mpr ht'
  refine ⟨h,hh,fun x => {y // g x y},inferInstance,B,M,fb,db,fm,nm,K,D,hk,hD,growth,?_,tw⟩
  refine height_transfer _ _ S.total hp ?_ S.positive 1 1 zero_lt_one zero_lt_one
    (Eventually.of_forall fun x => by simp) r hr ?_
  · filter_upwards [S.upper] with x hx
    refine (Nat.card_le_card_of_injective Subtype.val
      (Subtype.val_injective : Function.Injective (Subtype.val : {y // g x y} → Starts S I h x))).trans ?_
    exact (Nat.card_le_card_of_injective Subtype.val
      (Subtype.val_injective : Function.Injective (Subtype.val : Starts S I h x → S.Y x))).trans hx
  filter_upwards [frac] with x hx
  rwa [mul_one]

theorem quotient_from_switches (hs : Switches S T) (he : Enrollment S)
    (G : J → Type) [∀ t, AddCommGroup (G t)] [∀ t, Finite (G t)]
    (hg : ∀ t, Primary (G t)) (c : J → ℕ) (hc : ∀ t, c t ≤ 1) :
    Holds S (fun t X => attains X (G t) (c t)) ↔ T.compatible c :=
  quotient_iff S T (fun b => (hs b).mp) (enroll S T hs he) G hg c hc

theorem level_from_switches (hs : Switches S T) (he : Enrollment S)
    {ι : J → Type} [∀ t, Fintype (ι t)]
    (d : ∀ t, ι t → ℕ) (hd : ∀ t i, 0 < d t i) (L : ℕ) (hl : 0 < L) :
    Holds S (fun t => HasLevel (d t) L) ↔
      (∀ t, Paired L (d t)) ∧ T.compatible (fun t => Fintype.card (ι t)) :=
  level_iff S T (fun b => (hs b).mp) (enroll S T hs he) d hd L hl

end Nilsson.Hessian
