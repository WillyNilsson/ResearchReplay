module

public import Nilsson.PlaneExtract
public import Nilsson.PlaneDouble

/-!
Classification of finite two-groups carrying a perfect alternating
pairing. The forward implication allows an arbitrary target group.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Symplectic

open scoped Classical

variable {G H C : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup C]

def IsDouble (H : Type) [AddCommGroup H] :=
  ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G), Nonempty (H ≃+ G × G)

theorem decompose (n : ℕ) :
    ∀ (H : Type) [AddCommGroup H] [Finite H], Nat.card H = n →
      (∃ q : ℕ, ∀ v : H, (2^q : ℕ) • v = 0) → Perfect H C → IsDouble H := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H _ _ hn hk P
    have hu := Nat.find_spec hk
    have hm (k : ℕ) (hk' : k < Nat.find hk) := Nat.find_min hk hk'
    cases he : Nat.find hk with
    | zero =>
      rw [he] at hu
      have hz (x : H) : x = 0 := by simpa using hu x
      have hs : Subsingleton H := ⟨fun x y => (hz x).trans (hz y).symm⟩
      exact ⟨H,inferInstance,inferInstance,
        ⟨{ toFun := fun x => (x,x)
           invFun := Prod.fst
           left_inv := fun _ => rfl
           right_inv := fun _ => Subsingleton.elim _ _
           map_add' := fun _ _ => rfl }⟩⟩
    | succ k =>
      rw [he] at hu
      obtain ⟨K,ag,fi,hlt,hk',⟨P'⟩,⟨e⟩⟩ := extract P hu
        (hm k (show k < Nat.find hk by rw [he]; exact Nat.lt_succ_self _))
      obtain ⟨G,ab,fg,⟨d⟩⟩ := ih (Nat.card K) (hlt.trans_eq hn) K rfl ⟨k+1,hk'⟩ P'
      refine ⟨ZMod (2^(k+1)) × G,inferInstance,inferInstance,⟨?_⟩⟩
      exact (e.trans ((AddEquiv.refl _).prodCongr d)).trans (AddEquiv.prodProdProdComm _ _ _ _)

theorem Perfect.isDouble [Finite H] (P : Perfect H C)
    (primary : ∀ v : H, ∃ d : ℕ, (2^d : ℕ) • v = 0) : IsDouble H := by
  let _ := Fintype.ofFinite H
  choose d hd using primary
  refine decompose _ H rfl ⟨Finset.univ.sup d,fun v => ?_⟩ P
  have he : d v ≤ Finset.univ.sup d := Finset.le_sup (f := d) (Finset.mem_univ v)
  obtain ⟨k,hk⟩ := pow_dvd_pow 2 he
  rw [hk,mul_comm,mul_smul,hd,smul_zero]

theorem IsDouble.killed (e : H ≃+ G × G) {q : ℕ}
    (h : ∀ v : H, (2^q : ℕ) • v = 0) (v : G) : (2^q : ℕ) • v = 0 := by
  have he := congrArg e (h (e.symm (v,0)))
  rw [map_nsmul,e.apply_symm_apply,map_zero] at he
  exact congrArg Prod.fst he

theorem classify [Finite H] (q : ℕ) (killed : ∀ v : H, (2^q : ℕ) • v = 0) :
    Nonempty (Perfect H (ZMod (2^q))) ↔ IsDouble H := by
  constructor
  · rintro ⟨P⟩
    exact P.isDouble (fun v => ⟨q,killed v⟩)
  rintro ⟨G,ag,fi,⟨e⟩⟩
  exact double_perfect q (IsDouble.killed e killed) e

end Nilsson.Symplectic
