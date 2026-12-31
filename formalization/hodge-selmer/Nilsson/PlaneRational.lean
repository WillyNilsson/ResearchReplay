module

public import Nilsson.PlaneClassification

/-!
The pairing-valued version over the rational circle ℚ/ℤ.
The n-torsion consists exactly of the classes a/n.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Symplectic

open scoped Classical

variable {G H C : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup C]

abbrev QZ := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

theorem rational_torsion (n : ℕ) [NeZero n] :
    ∃ j : ZMod n →+ QZ, Function.Injective j ∧
      ∀ x : QZ, n • x = 0 → ∃ t, j t = x := by
  let p := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))
  have pos : (n : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne n
  let v : ℤ →+ ℚ := AddMonoidHom.mk' (fun a : ℤ => (a : ℚ) / n)
    (fun _ _ => by rw [Int.cast_add,add_div])
  let f := p.comp v
  have hf (a : ℤ) : f a = 0 ↔ ∃ k : ℤ, k * (n : ℤ) = a := by
    change p ((a : ℚ) / n) = 0 ↔ _
    rw [QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff,AddSubgroup.mem_zmultiples_iff]
    apply exists_congr
    intro k
    rw [zsmul_eq_mul,mul_one,eq_div_iff pos]
    norm_cast
  let g : {f : ℤ →+ QZ // f n = 0} := ⟨f,(hf _).mpr ⟨1,one_mul _⟩⟩
  refine ⟨ZMod.lift n g,(ZMod.lift_injective _).mpr ?_,fun x hx => ?_⟩
  · intro a ha
    obtain ⟨k,rfl⟩ := (hf _).mp ha
    rw [Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,mul_zero]
  obtain ⟨r,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) x
  rw [← map_nsmul,nsmul_eq_mul,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_zmultiples_iff] at hx
  obtain ⟨a,ha⟩ := hx
  rw [zsmul_eq_mul,mul_one] at ha
  refine ⟨(a : ZMod n),?_⟩
  rw [ZMod.lift_coe]
  change p ((a : ℚ) / n) = p r
  exact congrArg p ((div_eq_iff pos).mpr (ha.trans (mul_comm _ _)))

def Perfect.change {n : ℕ} (P : Perfect H (ZMod n)) (killed : ∀ x : H, n • x = 0)
    (j : ZMod n →+ C) (inj : Function.Injective j)
    (onto : ∀ x : C, n • x = 0 → ∃ t, j t = x) : Perfect H C where
  B := AddMonoidHom.mk' (fun x => j.comp (P.B x)) (by
    intro x y
    apply AddMonoidHom.ext
    intro z
    simp only [map_add,AddMonoidHom.comp_apply,AddMonoidHom.add_apply])
  alt x := (congrArg j (P.alt x)).trans (map_zero _)
  iso := by
    constructor
    · intro x y h
      exact P.iso.1 (AddMonoidHom.ext fun z => inj (DFunLike.congr_fun h z))
    intro f
    choose g hg using fun x : H => onto (f x) (by rw [← map_nsmul,killed,map_zero])
    let a : H →+ ZMod n := AddMonoidHom.mk' g fun x y => inj (by rw [map_add,hg,hg,hg,map_add])
    obtain ⟨x,hx⟩ := P.iso.2 a
    refine ⟨x,AddMonoidHom.ext fun y => ?_⟩
    change j (P.B x y) = f y
    rw [hx]
    exact hg y

theorem rational_classification [Finite H] (primary : ∀ v : H, ∃ d : ℕ, (2^d : ℕ) • v = 0) :
    Nonempty (Perfect H QZ) ↔ IsDouble H := by
  constructor
  · rintro ⟨P⟩
    exact P.isDouble primary
  intro hd
  let _ := Fintype.ofFinite H
  choose d h using primary
  let q := Finset.univ.sup d
  have he (v : H) : (2^q : ℕ) • v = 0 := by
    have hu : d v ≤ q := Finset.le_sup (f := d) (Finset.mem_univ v)
    obtain ⟨k,hk⟩ := pow_dvd_pow 2 hu
    rw [hk,mul_comm,mul_smul,h,smul_zero]
  obtain ⟨P⟩ := (classify q he).mpr hd
  obtain ⟨j,hj,hj'⟩ := rational_torsion (2^q)
  exact ⟨P.change he j hj hj'⟩
end Nilsson.Symplectic
