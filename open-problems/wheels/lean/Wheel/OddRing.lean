import Wheel.Fan
import Wheel.General

/-!
For an odd ring, a projective fan sum yields a side bit on exterior
edge directions.  It negates on antipodes and is constant on the
corners of the exterior graph.
-/

namespace Wheel
noncomputable section
open Finset
variable {V I : Type*} [Fintype I]

structure OddRing (C : Config V) (I : Type*) [Fintype I] where
  pos : I → V
  next : Equiv.Perm I
  odd : Odd (Fintype.card I)
  edge : ∀ i, C.E (pos i) (pos (next i))
  turn : ∀ i, pos (next.symm i) ≠ pos (next i)

namespace OddRing
variable {C : Config V} (R : OddRing C I)
variable {y z w : V} {r : Pt}

def out (y : V) := ∀ i, R.pos i≠y

def a (i : I) := C.dir (R.pos i) (R.pos (R.next.symm i))
def b (i : I) := C.dir (R.pos i) (R.pos (R.next i))

theorem a_next (i : I) : R.a (R.next i) = -R.b i := by
  rw [a, Equiv.symm_apply_apply, b, C.rev]

theorem prev (i : I) : C.E (R.pos i) (R.pos (R.next.symm i)) := by
  simpa only [Equiv.apply_symm_apply] using C.symm (R.edge (R.next.symm i))

theorem apart (i : I) (hy : R.out y) (hw : R.out w) (h₁ : C.E y w) (h₂ : C.E y z) :
    Apart (R.a i) (R.b i) (C.dir y w) (C.dir y z) :=
  C.apart (R.prev i) (R.edge i) h₁ h₂ (hy i) (hw i) (hy _) (hy _)

theorem det_a (hr : C.Generic r) (i : I) (hy : R.out y) (hw : R.out w)
    (h₁ : C.E y w) : det r (R.a i) (C.dir y w) ≠ 0 := by
  obtain ⟨hu,hv⟩ := (R.apart i hy hw h₁ h₁).left
  exact hr (R.prev i) h₁ hu hv

theorem det_b (hr : C.Generic r) (i : I) (hy : R.out y) (hw : R.out w)
    (h₁ : C.E y w) : det r (R.b i) (C.dir y w) ≠ 0 := by
  obtain ⟨hu,hv⟩ := (R.apart i hy hw h₁ h₁).flip.left
  exact hr (R.edge i) h₁ hu hv

theorem det_b' (hr : C.Generic r) (i : I) (hy : R.out y) (hw : R.out w)
    (h₁ : C.E y w) : det (R.b i) r (C.dir y w) ≠ 0 := by
  rw [det_swap]
  exact neg_ne_zero.mpr (R.det_b hr i hy hw h₁)

theorem det_ab (hr : C.Generic r) (i : I) : det r (R.a i) (R.b i) ≠ 0 :=
  C.corner hr (R.prev i) (R.edge i) (R.turn i)

def localBit (r : Pt) (i : I) (c : Pt) : Bit :=
  fan r (R.a i) (R.b i) c + sg (det r (R.b i) c)

def side (r c : Pt) : Bit := ∑ i, R.localBit r i c

theorem side_neg (hr : C.Generic r) (hy : R.out y) (hw : R.out w)
    (he : C.E y w) : R.side r (-C.dir y w)=R.side r (C.dir y w)+1 := by
  have H (i : I) : R.localBit r i (-C.dir y w)=R.localBit r i (C.dir y w)+1 := by
    rw [localBit, localBit, fan_neg (R.apart i hy hw he he) (R.det_ab hr i)
      (R.det_b' hr i hy hw he) (R.det_a hr i hy hw he),
      det_neg₃, sg_neg (R.det_b hr i hy hw he),add_assoc]
  have hcard : (Fintype.card I : Bit)=1 := by
    obtain ⟨n,hn⟩ := R.odd
    rw [hn,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    rw [show ((2:ℕ) : Bit)=0 by decide +kernel,zero_mul,zero_add]
  rw [side,side]
  simp_rw [H]
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,hcard,mul_one]

theorem side_eq (hr : C.Generic r) (hy : R.out y) (hw : R.out w) (hz : R.out z)
    (h₁ : C.E y w) (h₂ : C.E y z) :
    R.side r (C.dir y w)=R.side r (C.dir y z) := by
  by_cases hwz : w=z
  · rw [hwz]
  let c := C.dir y w
  let d := C.dir y z
  have hq : det c d r≠0 := by
    rw [← det_cycle r c d]
    exact C.corner hr h₁ h₂ hwz
  have H (i : I) : R.localBit r i c+R.localBit r i d =
      cut r (R.a i) c d + cut r (-(R.b i)) c d := by
    have h := R.apart i hy hw h₁ h₂
    have hc := fan_change h (R.det_ab hr i) hq (R.det_a hr i hy hw h₁)
      (R.det_a hr i hy hz h₂) (R.det_b' hr i hy hw h₁) (R.det_b' hr i hy hz h₂)
    have hd := cut_neg h.flip (R.det_b hr i hy hw h₁) (R.det_b hr i hy hz h₂) hq
    unfold localBit
    rw [add_add_add_comm,hc,←hd]
    rw [show ∀ x y z : Bit, x+y+(y+z)=x+z by decide +kernel]
  rw [← bit_sum]
  change (∑ i, R.localBit r i c) + (∑ i, R.localBit r i d) = 0
  rw [←sum_add_distrib]
  simp_rw [H]
  rw [sum_add_distrib]
  have he := Equiv.sum_comp R.next (fun i => cut r (R.a i) c d)
  simp_rw [a_next] at he
  rw [he, bit_self]

end OddRing

end
end Wheel

