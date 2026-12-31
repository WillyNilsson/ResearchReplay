module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel

/-! Splitting off one vector in an orthogonal family of Clifford generators.
The two pieces need only exist. No monomial basis theorem is used. -/
@[expose] public section
noncomputable section
namespace Nilsson.Kuga
open CliffordAlgebra Module

variable {K T I : Type*} [Field K] [AddCommGroup T] [Module K T]
    (Q : QuadraticForm K T) (v : I → T)

def part (S : Finset I) := Algebra.adjoin K ((fun i => ι Q (v i)) '' (S : Set I))

theorem parity {S : Finset I} {x : CliffordAlgebra Q} (hx : x ∈ part Q v S) :
    involute x ∈ part Q v S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    rw [involute_ι]
    exact (part Q v S).neg_mem (Algebra.subset_adjoin ⟨i,hi,rfl⟩)
  | algebraMap a =>
    rw [AlgHom.commutes]
    exact (part Q v S).algebraMap_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

variable (orth : ∀ i j, i ≠ j → Q.IsOrtho (v i) (v j))
    {S : Finset I} {i : I} (hi : i ∉ S)

include orth hi in
theorem slide {x : CliffordAlgebra Q} (hx : x ∈ part Q v S) :
    x * ι Q (v i) = ι Q (v i) * involute x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j,hj,rfl⟩ := hx
    rw [involute_ι,mul_neg]
    exact ι_mul_ι_comm_of_isOrtho (orth j i (fun e => hi (e ▸ hj)))
  | algebraMap a => rw [AlgHom.commutes,Algebra.commutes]
  | add x y _ _ hx hy => rw [map_add,add_mul,mul_add,hx,hy]
  | mul x y _ _ hx hy => rw [map_mul,mul_assoc,hy,← mul_assoc,hx,mul_assoc]

include orth hi in
theorem expand {a b : CliffordAlgebra Q} (ha : a ∈ part Q v S) (hb : b ∈ part Q v S)
    (c d : CliffordAlgebra Q) :
    (a + ι Q (v i)*b) * (c + ι Q (v i)*d) =
      (a*c + algebraMap K _ (Q (v i)) * (involute b*d)) +
        ι Q (v i) * (involute a*d+b*c) := by
  rw [add_mul,mul_add,mul_add,← mul_assoc a,slide Q v orth hi ha,
    mul_assoc (ι Q (v i)) b,mul_assoc (ι Q (v i)) b,
    ← mul_assoc b,slide Q v orth hi hb,mul_assoc _ (involute b) d,
    ← mul_assoc (ι Q (v i)) (ι Q (v i)),
    ι_sq_scalar]
  simp only [mul_add,mul_assoc]
  abel

include orth hi in
theorem decompose [DecidableEq I] {x : CliffordAlgebra Q} (hx : x ∈ part Q v (insert i S)) :
    ∃ a ∈ part Q v S, ∃ b ∈ part Q v S, x = a + ι Q (v i)*b := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j,hj,rfl⟩ := hx
    rcases Finset.mem_insert.mp hj with rfl|e
    · exact ⟨0,zero_mem _,1,one_mem _,by simp⟩
    exact ⟨_,Algebra.subset_adjoin ⟨j,e,rfl⟩,0,zero_mem _,by simp⟩
  | algebraMap a => exact ⟨_,(part Q v S).algebraMap_mem a,0,zero_mem _,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    obtain ⟨c,hc,d,hd,rfl⟩ := hy
    exact ⟨_,add_mem ha hc,_,add_mem hb hd,by rw [mul_add]; abel⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    obtain ⟨c,hc,d,hd,rfl⟩ := hy
    exact ⟨_,add_mem (mul_mem ha hc) (mul_mem ((part Q v S).algebraMap_mem _)
      (mul_mem (parity Q v hb) hd)),_,add_mem (mul_mem (parity Q v ha) hd)
        (mul_mem hb hc),expand Q v orth hi ha hb c d⟩

end Nilsson.Kuga
