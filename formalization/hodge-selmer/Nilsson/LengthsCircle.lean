module

public import Nilsson.LengthsLift
public import Nilsson.LengthsTower

/-!
Explicit two-primary divisible groups inside ℚ/ℤ and the
split extension realizing the proposed finite pattern.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Lengths

open Symplectic Finset
open scoped Classical

variable {H G : Type} [AddCommGroup H] [AddCommGroup G]

def BinaryCircle : AddSubgroup QZ where
  carrier := {x | ∃ d : ℕ, (2^d : ℕ) • x = 0}
  add_mem' := by
    rintro x y ⟨j,hj⟩ ⟨k,hk⟩
    exact ⟨max j k,by rw [smul_add,enlarge (le_max_left _ _) hj,
      enlarge (le_max_right _ _) hk,zero_add]⟩
  zero_mem' := ⟨0,smul_zero _⟩
  neg_mem' := by
    rintro x ⟨j,hj⟩
    exact ⟨j,by rw [smul_neg,hj,neg_zero]⟩

theorem circle_primary : Primary BinaryCircle := by
  intro x
  obtain ⟨j,hj⟩ := x.property
  exact ⟨j,Subtype.ext hj⟩

theorem circle_half (x : BinaryCircle) : ∃ y : BinaryCircle, (2 : ℕ) • y = x := by
  let _ := rationalDiv
  obtain ⟨j,hj⟩ := x.property
  obtain ⟨y,hy⟩ := DivisibleBy.surjective_smul QZ ℤ (by decide : (2:ℤ) ≠ 0) x.val
  have he : (2 : ℕ) • y = x.val := by rw [← natCast_zsmul]; exact hy
  exact ⟨⟨y,j+1,by rw [pow_succ,mul_smul,he,hj]⟩,Subtype.ext he⟩

theorem circle_card : Nat.card (Tor BinaryCircle 1) = 2 := by
  obtain ⟨f,hi,hu⟩ := rational_torsion 2
  have he (x : ZMod 2) : (2^1 : ℕ) • f x = 0 := by
    rw [pow_one,← map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero]
  let g : ZMod 2 → Tor BinaryCircle 1 := fun x => ⟨⟨f x,1,he x⟩,Subtype.ext (he x)⟩
  have hg : Function.Bijective g := by
    constructor
    · exact fun _ _ h => hi (congrArg (fun z => z.val.val) h)
    intro x
    have hh : (2 : ℕ) • x.val.val = 0 := congrArg Subtype.val x.property
    obtain ⟨t,ht⟩ := hu x.val.val hh
    exact ⟨t,Subtype.ext (Subtype.ext ht)⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg),Nat.card_eq_fintype_card,ZMod.card]

abbrev Points (c : ℕ) := Fin c → BinaryCircle

theorem points_card (c : ℕ) : Nat.card (Tor (Points c) 1) = 2^c := by
  let g : Tor (Points c) 1 ≃ (Fin c → Tor BinaryCircle 1) :=
    (Equiv.subtypeEquivRight (fun _ => funext_iff)).trans
      (Equiv.subtypePiEquivPi (p := fun (_ : Fin c) (x : BinaryCircle) => (2^1 : ℕ) • x = 0))
  rw [Nat.card_congr g,Nat.card_fun,circle_card,Nat.card_fin]

theorem points_primary (c : ℕ) : Primary (Points c) := by
  intro x
  choose d hd using fun i => circle_primary (x i)
  refine ⟨univ.sup d,funext fun i => ?_⟩
  exact enlarge (le_sup (f := d) (mem_univ i)) (hd i)

theorem Primary.prod (hp : Primary H) (gp : Primary G) : Primary (H × G) := by
  rintro ⟨x,y⟩
  obtain ⟨j,hj⟩ := hp x
  obtain ⟨k,hk⟩ := gp y
  exact ⟨max j k,Prod.ext (enlarge (le_max_left _ _) hj) (enlarge (le_max_right _ _) hk)⟩

def split (c : ℕ) (G : Type) [AddCommGroup G] : Family (Points c × G) G where
  π := AddMonoidHom.snd _ _
  onto := fun x => ⟨(0,x),rfl⟩
  half := by
    intro x
    choose y hy using fun i => circle_half (x.val.1 i)
    have hx : x.val.2 = 0 := x.property
    exact ⟨⟨(y,0),rfl⟩,Subtype.ext (Prod.ext (funext hy) ((smul_zero (2:ℕ) : (2:ℕ) • (0:G) = 0).trans hx.symm))⟩

def split_kernel (c : ℕ) (G : Type) [AddCommGroup G] :
    (split c G).π.ker ≃+ Points c where
  toFun x := x.val.1
  invFun x := ⟨(x,0),rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl (show 0 = x.val.2 from
    (show x.val.2 = 0 from x.property).symm))
  right_inv _ := rfl
  map_add' _ _ := rfl

end Nilsson.Lengths
