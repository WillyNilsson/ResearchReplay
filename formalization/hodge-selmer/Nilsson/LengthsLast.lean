module

public import Nilsson.LengthsOccurs

/-!
At most one vector in the final column forces the full residual
corank and rules out any unseen finite factors.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Lengths

open Symplectic Finset
open scoped Classical

variable {H G : Type} [AddCommGroup H] [AddCommGroup G]

structure Last (H : Type) [AddCommGroup H] (L : ℕ) (Q : Type) [AddCommGroup Q] (c : ℕ)
    where
  shape : Level H (L+1) ≃+ Full (L+1) c × Q
  killed : ∀ x : Q, (2^L : ℕ) • x = 0

theorem Last.card {Q : Type} [AddCommGroup Q] {L c : ℕ} (T : Last H L Q c)
    {j : ℕ} (hj : j ≤ L+1) :
    Nat.card (Tor H j) = 2^(c*j) * Nat.card (Tor Q j) := by
  have he := tor_card T.shape j
  rwa [tor_level,tor_prod,tor_full,min_eq_right hj] at he

theorem tor_saturate {L : ℕ} (h : ∀ x : G, (2^L : ℕ) • x = 0)
    {j : ℕ} (hj : L ≤ j) :
    Nat.card (Tor G j) = Nat.card G :=
  Nat.card_congr (Equiv.subtypeUnivEquiv (fun x => enlarge hj (h x)))

theorem bounded_of_stable [Finite G] (hp : Primary G) (L : ℕ)
    (h : Nat.card (Tor G L) = Nat.card (Tor G (L+1))) :
    ∀ x : G, (2^L : ℕ) • x = 0 := by
  obtain ⟨ι,fi,d,_,⟨u⟩⟩ := decompose hp
  rw [← tor_card u,← tor_card u,tor_product,tor_product,Nat.pow_right_inj (by decide : 1 < 2),
    size_succ] at h
  have hd (i : ι) : d i ≤ L := by
    by_contra! hgt
    have hn : Nonempty {k // L < d k} := ⟨⟨i,hgt⟩⟩
    have ht : 0 < tail d L := Fintype.card_pos
    omega
  intro x
  obtain ⟨y,rfl⟩ := u.surjective x
  rw [← map_nsmul,product_killed d hd,map_zero]

theorem even_jump [Finite G] (hp : Primary G) (P : Perfect G QZ) (L : ℕ) :
    ∃ t : ℕ, Nat.card (Tor G (L+1)) = 2^(2*t) * Nat.card (Tor G L) := by
  obtain ⟨A,ga,fa,⟨e⟩⟩ := P.isDouble hp
  have ha : Primary A := by
    intro x
    obtain ⟨k,hk⟩ := hp (e.symm (x,0))
    have hu := congrArg e hk
    rw [map_nsmul,e.apply_symm_apply,map_zero] at hu
    exact ⟨k,congrArg Prod.fst hu⟩
  obtain ⟨ι,fi,d,_,⟨u⟩⟩ := decompose ha
  refine ⟨tail d L,?_⟩
  rw [tor_card e,tor_card e,tor_prod,tor_prod,← tor_card u,← tor_card u,tor_product,
    tor_product,size_succ,pow_add,Nat.two_mul,pow_add]
  ring

theorem last_invariant [Finite G] (hp : Primary G) (P : Perfect G QZ)
    (D : Family H G) (r : ℕ) (hr : Nat.card (Tor D.π.ker 1) = 2^r)
    {Q : Type} [AddCommGroup Q] [Finite Q] {L c : ℕ} (hc : c ≤ 1) (T : Last H L Q c) :
    r = c ∧ (∀ x : G, (2^L : ℕ) • x = 0) ∧ Nonempty (G ≃+ Q) := by
  have cmp (j : ℕ) (hj : j ≤ L+1) :
      2^(r*j) * Nat.card (Tor G j) = 2^(c*j) * Nat.card (Tor Q j) :=
    (D.level_count hr j).symm.trans (T.card hj)
  obtain ⟨t,ht⟩ := even_jump hp P L
  have h₀ := cmp L (Nat.le_succ L)
  have h₁ := cmp (L+1) le_rfl
  rw [tor_saturate T.killed le_rfl] at h₀
  rw [tor_saturate T.killed (Nat.le_succ L),ht,Nat.mul_succ,Nat.mul_succ,pow_add,pow_add] at h₁
  have eq : 2^(r+2*t) * (2^(r*L) * Nat.card (Tor G L)) =
      2^c * (2^(r*L) * Nat.card (Tor G L)) := by
    calc
      _ = 2^(r*L) * 2^r * (2^(2*t) * Nat.card (Tor G L)) := by rw [pow_add]; ring
      _ = _ := by rw [h₁,h₀]; ring
  have hpos : 0 < 2^(r*L) * Nat.card (Tor G L) := by rw [h₀]; exact Nat.mul_pos (by positivity) Nat.card_pos
  have he := (Nat.pow_right_inj (by decide : 1 < 2)).mp (Nat.eq_of_mul_eq_mul_right hpos eq)
  have rc : r = c := by omega
  have hkill := bounded_of_stable hp L (by rw [ht,show t = 0 by omega]; simp)
  have hq : Primary Q := fun x => ⟨L,T.killed x⟩
  refine ⟨rc,hkill,(determine hp hq).mpr fun j => ?_⟩
  have eq' (k : ℕ) (hk : k ≤ L+1) : Nat.card (Tor G k) = Nat.card (Tor Q k) := by
    have := cmp k hk
    rw [rc] at this
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  rcases le_total j L with hj|hj
  · exact eq' _ (by omega)
  have he' := eq' L (by omega)
  rw [tor_saturate hkill le_rfl,tor_saturate T.killed le_rfl] at he'
  rw [tor_saturate hkill hj,tor_saturate T.killed hj,he']

end Nilsson.Lengths
