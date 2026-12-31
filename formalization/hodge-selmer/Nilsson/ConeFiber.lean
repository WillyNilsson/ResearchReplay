module

public import Nilsson.ConeImage
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Every matrix, including zero, has exactly q−1 parameters. -/

@[expose] public section
noncomputable section
namespace Nilsson.Cone
open Matrix Module
open scoped Classical

variable {k ι : Type*} [Field k] [Fintype ι]

def scale (u : Parameters k ι) (a : kˣ) : Parameters k ι :=
  (u.1 / a^2,(a : k) • u.2)

theorem scale_point (u : Parameters k ι) (a : kˣ) : point (scale u a) = point u := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  change matrix (scale u a) i j = matrix u i j
  simp only [entry,scale,Units.val_div_eq_div_val,Units.val_pow_eq_pow_val,Pi.smul_apply,
    smul_eq_mul]
  field_simp

omit [Fintype ι] in
theorem scale_inj (u : Parameters k ι) (hu : u.2 ≠ 0) : Function.Injective (scale u) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  intro a b he
  exact Units.ext (mul_right_cancel₀ hi
    (congrArg (fun z : Parameters k ι => z.2 i) he))

theorem scale_onto (u v : Parameters k ι) (hi : u.2 ≠ 0) (he : point v = point u) :
    ∃ a : kˣ, scale u a = v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hi
  change u.2 i ≠ 0 at hi
  have h (r s : ι) : (v.1 : k) * (v.2 r * v.2 s) = (u.1 : k) * (u.2 r * u.2 s) :=
    congrArg (fun z : Points k ι => z.val r s) he
  have hv : v.2 i ≠ 0 := by
    intro hz
    exact mul_ne_zero u.1.ne_zero (mul_ne_zero hi hi) (by rw [← h,hz,zero_mul,mul_zero])
  let a := Units.mk0 _ (div_ne_zero hv hi)
  refine ⟨a,Prod.ext (Units.ext ?_) ?_⟩
  · change ((u.1 / a^2 : kˣ) : k) = v.1
    rw [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val,div_eq_iff (pow_ne_zero _ a.ne_zero)]
    change (u.1 : k) = v.1 * (v.2 i / u.2 i)^2
    rw [div_pow,← mul_div_assoc,eq_div_iff (pow_ne_zero _ hi),pow_two,pow_two,h]
  funext j
  change (v.2 i / u.2 i) * u.2 j = v.2 j
  rw [div_mul_eq_mul_div,div_eq_iff hi]
  apply mul_left_cancel₀ (mul_ne_zero v.1.ne_zero hv)
  calc
    _ = ((v.1 : k) * (v.2 i * v.2 i)) * u.2 j := by ring
    _ = (u.1 : k) * (u.2 i * u.2 j) * u.2 i := by rw [h]; ring
    _ = _ := by rw [← h]; ring

theorem fiber (A : Points k ι) : Nonempty ({u // point u = A} ≃ kˣ) := by
  obtain ⟨u,rfl⟩ := onto A
  by_cases hn : u.2 ≠ 0
  · let f : kˣ → {v // point v = point u} := fun a => ⟨scale u a,scale_point u a⟩
    refine ⟨(Equiv.ofBijective f ⟨fun _ _ h => scale_inj u hn (congrArg Subtype.val h),?_⟩).symm⟩
    rintro ⟨v,hv⟩
    obtain ⟨a,ha⟩ := scale_onto u v hn hv
    exact ⟨a,Subtype.ext ha⟩
  replace hn := not_ne_iff.mp hn
  let f : kˣ → {v // point v = point u} := fun a =>
    ⟨(a,0),Subtype.ext (show matrix (a,0) = matrix u by simp [matrix,hn])⟩
  refine ⟨(Equiv.ofBijective f ⟨fun _ _ h => congrArg (fun z => z.val.1) h,?_⟩).symm⟩
  rintro ⟨v,hv⟩
  refine ⟨v.1,Subtype.ext (Prod.ext rfl ?_)⟩
  change 0 = v.2
  funext i
  have h : (v.1 : k) * (v.2 i * v.2 i) = (u.1 : k) * (u.2 i * u.2 i) :=
    congrArg (fun z : Points k ι => z.val i i) hv
  rw [hn,Pi.zero_apply,mul_zero,mul_zero] at h
  exact (mul_self_eq_zero.mp ((mul_eq_zero.mp h).resolve_left v.1.ne_zero)).symm

end Nilsson.Cone
end
