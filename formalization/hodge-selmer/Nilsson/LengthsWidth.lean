module

public import Nilsson.LengthsObserved

/-!
Computing the exact auxiliary dimensions from prescribed cyclic
factors and recovering corank parity at a single level.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Lengths

open Selmer Symplectic
open scoped Classical
attribute [local instance] Record.h Record.g Record.finite

variable {ι : Type} [Fintype ι] (d : ι → ℕ) {L : ℕ}

theorem width_card (G : Type) [AddCommGroup G] [Finite G] :
    Nat.card (Tor (G × G) 1) = 2^width G := by
  obtain ⟨ι',fi,e,he,⟨v⟩⟩ := cyclic_powers (Level G 1) 1 (level_killed _)
  have hc : Nat.card (Tor G 1) = 2^Fintype.card ι' := by
    change Nat.card (Level G 1) = _
    rw [← Nat.card_congr v.toEquiv,Nat.card_pi]
    have hz (i : ι') : e i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (he i))
    simp [hz,Nat.card_eq_fintype_card]
  rw [tor_prod,hc]
  change Nat.card (Killed G) = _ at hc
  rw [width,hc,Nat.log_pow (by decide : 1 < 2),Nat.two_mul,pow_add]

def Dim (X : Record) (a : ℕ) := Nat.card (Tor X.H 1) = 2^a

theorem dimension_quotient (X : Record) (G : Type) [AddCommGroup G] [Finite G]
    (c : ℕ) (h : attains X G c) : Dim X (width G + c) := by
  obtain ⟨hr,⟨u⟩⟩ := h
  rw [Dim,X.D.level_count hr,tor_card u,width_card,Nat.mul_one,Nat.add_comm,pow_add]

theorem shape_width (hd : ∀ i, 0 < d i) (hl : 0 < L)
    (G : Type) [AddCommGroup G] [Finite G] (c : ℕ) (u : Product d ≃+ Full L c × G × G) :
    width G + c = Fintype.card ι := by
  have eq := tor_card u 1
  rw [tor_product,size_one _ hd,tor_prod,tor_full,min_eq_right hl,Nat.mul_one,
    width_card,← pow_add] at eq
  rw [Nat.add_comm]
  exact ((Nat.pow_right_inj (by decide : 1 < 2)).mp eq).symm

def HasLevel (L : ℕ) (X : Record) := Nonempty (Level X.H L ≃+ Product d)

theorem dimension_level (hd : ∀ i, 0 < d i) (hl : 0 < L)
    (X : Record) (h : HasLevel d L X) : Dim X (Fintype.card ι) := by
  obtain ⟨e⟩ := h
  have he := tor_card e 1
  rwa [tor_level,min_eq_right hl,tor_product,size_one _ hd] at he

theorem from_level (hd : ∀ i, 0 < d i) (hl : 0 < L)
    (X : Record) (h : HasLevel d L X) :
    Paired L d ∧ ∃ c : ℕ, Nat.card (Tor X.D.π.ker 1) = 2^c ∧ Fintype.card ι % 2 = c % 2 := by
  obtain ⟨e⟩ := h
  have ft : Finite (Tor X.H 1) := by
    let f : Tor X.H 1 → Product d := fun x => e ⟨x.val,enlarge hl x.property⟩
    apply Finite.of_injective f
    exact fun _ _ he => Subtype.ext (congrArg (fun z : Level X.H L => z.val) (e.injective he))
  obtain ⟨c,hc⟩ := kernel_size X.D ft
  have ho : Occurs (Product d) L c :=
    ⟨X.H,_,X.G,_,X.finite,X.D,X.primary,⟨X.pairing⟩,hc,⟨e.symm⟩⟩
  have hh := necessary d hd L c hl ho
  exact ⟨hh.1,c,hc,hh.2.2⟩

end Nilsson.Lengths
