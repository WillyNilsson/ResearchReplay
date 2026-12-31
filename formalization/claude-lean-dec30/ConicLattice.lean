import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The lattice of degrees for half-fibers (ConicLattice)

`A = ℤ × (I → ℤ)`: the first coordinate counts whole fibers `T`, coordinate `i`
counts lines `l_i` over the double fiber `i` (half-fibers).
`phi (a,x) = (2a + ∑ x, x mod 2)` (degree, parity).
`rel b = (-∑ b, 2b)` encodes the doubling relations `2 l_i = T`.
-/

namespace ConicLattice

/-- Degree and parity map. -/
def phi (I : Type*) [Fintype I] : ℤ × (I → ℤ) →+ ℤ × (I → ZMod 2) :=
  AddMonoidHom.mk'
    (fun p => (2 * p.1 + ∑ i, p.2 i, fun i => ((p.2 i : ℤ) : ZMod 2)))
    (by
      intro p q
      refine Prod.ext ?_ ?_
      · show 2 * (p.1 + q.1) + ∑ i, (p.2 i + q.2 i)
            = (2 * p.1 + ∑ i, p.2 i) + (2 * q.1 + ∑ i, q.2 i)
        rw [Finset.sum_add_distrib]; ring
      · funext i
        show (((p.2 i + q.2 i : ℤ)) : ZMod 2) = (p.2 i : ZMod 2) + (q.2 i : ZMod 2)
        exact Int.cast_add _ _)

/-- The doubling relations `b ↦ (-∑ b, 2b)`. -/
def rel (I : Type*) [Fintype I] : (I → ℤ) →+ ℤ × (I → ℤ) :=
  AddMonoidHom.mk' (fun b => (-∑ i, b i, fun i => 2 * b i))
    (by
      intro b c
      refine Prod.ext ?_ ?_
      · show -∑ i, (b i + c i) = -∑ i, b i + -∑ i, c i
        rw [Finset.sum_add_distrib]; ring
      · funext i
        show 2 * (b i + c i) = 2 * b i + 2 * c i
        ring)

/-- A line over `i` (half-fiber). -/
def line (I : Type*) [DecidableEq I] (i : I) : ℤ × (I → ℤ) :=
  (0, (Pi.single i (1 : ℤ) : I → ℤ))

/-- A whole fiber `T`. -/
def fiber (I : Type*) : ℤ × (I → ℤ) := (1, 0)

variable {I : Type*} [Fintype I]

theorem phi_fst (p : ℤ × (I → ℤ)) : (phi I p).1 = 2 * p.1 + ∑ i, p.2 i := rfl

theorem phi_snd (p : ℤ × (I → ℤ)) (i : I) :
    (phi I p).2 i = ((p.2 i : ℤ) : ZMod 2) := rfl

theorem two_zmod : (2 : ZMod 2) = 0 := by decide

-- Scope: the kernel of (degree, parity) is exactly the subgroup of doubling relations.
theorem ker_eq : (phi I).ker = (rel I).range := by
  ext p
  obtain ⟨a, x⟩ := p
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  constructor
  · intro h
    have h1 : 2 * a + ∑ i, x i = 0 := by
      have := congrArg Prod.fst h
      rw [phi_fst] at this
      exact this
    have h2 : ∀ i, ((x i : ℤ) : ZMod 2) = 0 := by
      intro i
      have := congrFun (congrArg Prod.snd h) i
      rw [phi_snd] at this
      exact this
    have hex : ∀ i, ∃ c : ℤ, x i = 2 * c := by
      intro i
      obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) 2).1 (h2 i)
      exact ⟨c, by exact_mod_cast hc⟩
    choose b hb using hex
    have hs : ∑ i, x i = 2 * ∑ i, b i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => hb i)
    refine ⟨b, Prod.ext ?_ ?_⟩
    · show -∑ i, b i = a
      linarith
    · funext i
      show 2 * b i = x i
      rw [hb i]
  · rintro ⟨b, hb⟩
    rw [← hb]
    refine Prod.ext ?_ ?_
    · rw [phi_fst]
      show 2 * (-∑ i, b i) + ∑ i, 2 * b i = 0
      rw [← Finset.mul_sum]; ring
    · funext i
      rw [phi_snd]
      show (((2 * b i : ℤ)) : ZMod 2) = 0
      rw [Int.cast_mul, Int.cast_ofNat, two_zmod, zero_mul]

-- Scope: the image of (degree, parity) is exactly {(d,e) | d mod 2 = ∑ e}.
theorem range_iff (p : ℤ × (I → ZMod 2)) :
    p ∈ (phi I).range ↔ ((p.1 : ℤ) : ZMod 2) = ∑ i, p.2 i := by
  obtain ⟨d, e⟩ := p
  rw [AddMonoidHom.mem_range]
  constructor
  · rintro ⟨⟨a, x⟩, hq⟩
    rw [← hq, phi_fst]
    show ((2 * a + ∑ i, x i : ℤ) : ZMod 2) = ∑ i, ((x i : ℤ) : ZMod 2)
    rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat, two_zmod, zero_mul, zero_add,
      Int.cast_sum]
  · intro hd
    have hd' : ((d : ℤ) : ZMod 2) = ∑ i, e i := hd
    have hx : ∀ i, (((((e i).val : ℕ) : ℤ)) : ZMod 2) = e i := by
      intro i
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hdiv : ((2 : ℕ) : ℤ) ∣ d - ∑ i, (((e i).val : ℕ) : ℤ) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1
      rw [Int.cast_sub, Int.cast_sum, hd', Finset.sum_congr rfl (fun i _ => hx i),
        sub_self]
    obtain ⟨c, hc⟩ := hdiv
    push_cast at hc
    refine ⟨(c, fun i => (((e i).val : ℕ) : ℤ)), Prod.ext ?_ ?_⟩
    · rw [phi_fst]
      show 2 * c + ∑ i, (((e i).val : ℕ) : ℤ) = d
      linarith
    · funext i
      rw [phi_snd]
      exact hx i

/-! Degree-zero part modulo relations is the even subspace `{e | ∑ e = 0}`:
(a) parity of degree-zero classes lies in it, (b) every even vector arises,
(c) two degree-zero classes have the same parity iff they differ by a relation.
Together: (degree-zero part)/(relations) ≅ even subspace via parity. -/

-- Scope: (a) parity of a degree-zero element is even.
theorem deg_zero_even (p : ℤ × (I → ℤ)) (h0 : (phi I p).1 = 0) :
    ∑ i, (phi I p).2 i = 0 := by
  have := (range_iff (phi I p)).1 (AddMonoidHom.mem_range.2 ⟨p, rfl⟩)
  rw [h0, Int.cast_zero] at this
  exact this.symm

-- Scope: (b) every even vector is the parity of a degree-zero element.
theorem even_surj (e : I → ZMod 2) (he : ∑ i, e i = 0) :
    ∃ p : ℤ × (I → ℤ), (phi I p).1 = 0 ∧ (phi I p).2 = e := by
  obtain ⟨p, hp⟩ := AddMonoidHom.mem_range.1
    ((range_iff ((0 : ℤ), e)).2 (by
      show ((0 : ℤ) : ZMod 2) = ∑ i, e i
      rw [Int.cast_zero, he]))
  exact ⟨p, by rw [hp], by rw [hp]⟩

-- Scope: (c) injectivity modulo relations on the degree-zero part.
theorem deg_zero_rel (p q : ℤ × (I → ℤ)) (hp : (phi I p).1 = 0) (hq : (phi I q).1 = 0) :
    (phi I p).2 = (phi I q).2 ↔ p - q ∈ (rel I).range := by
  rw [← ker_eq, AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
  constructor
  · intro h
    exact Prod.ext (hp.trans hq.symm) h
  · intro h
    rw [h]

-- Scope: the doubling relation 2 l_i = T holds modulo relations.
theorem two_lines_eq_fiber [DecidableEq I] (i : I) :
    line I i + line I i - fiber I = rel I (Pi.single i (1 : ℤ) : I → ℤ) := by
  refine Prod.ext ?_ ?_
  · show (0 : ℤ) + 0 - 1 = -∑ k, (Pi.single i (1 : ℤ) : I → ℤ) k
    simp
  · funext k
    show (Pi.single i (1 : ℤ) : I → ℤ) k + (Pi.single i (1 : ℤ) : I → ℤ) k - 0
        = 2 * (Pi.single i (1 : ℤ) : I → ℤ) k
    ring

-- Scope: the difference of a line over i and a line over j has degree 0 and parity e_i+e_j.
theorem line_diff [DecidableEq I] (i j : I) :
    phi I (line I i - line I j) =
      (0, (Pi.single i (1 : ZMod 2) : I → ZMod 2) + (Pi.single j (1 : ZMod 2) : I → ZMod 2)) := by
  refine Prod.ext ?_ ?_
  · rw [phi_fst]
    show 2 * ((0 : ℤ) - 0) + ∑ k, ((Pi.single i (1 : ℤ) : I → ℤ) k
        - (Pi.single j (1 : ℤ) : I → ℤ) k) = 0
    rw [Finset.sum_sub_distrib]
    simp
  · funext k
    rw [phi_snd]
    show ((((Pi.single i (1 : ℤ) : I → ℤ) k - (Pi.single j (1 : ℤ) : I → ℤ) k : ℤ)) : ZMod 2)
        = (Pi.single i (1 : ZMod 2) : I → ZMod 2) k + (Pi.single j (1 : ZMod 2) : I → ZMod 2) k
    simp only [Pi.single_apply]
    split_ifs <;> first | decide | (simp; done) | (simp <;> decide)

-- Scope: empty I: the image is exactly the pairs with even degree.
theorem range_iff_empty [IsEmpty I] (p : ℤ × (I → ZMod 2)) :
    p ∈ (phi I).range ↔ ((p.1 : ℤ) : ZMod 2) = 0 := by
  rw [range_iff, Finset.univ_eq_empty, Finset.sum_empty]

end ConicLattice

#print axioms ConicLattice.ker_eq
#print axioms ConicLattice.range_iff
#print axioms ConicLattice.deg_zero_even
#print axioms ConicLattice.even_surj
#print axioms ConicLattice.deg_zero_rel
#print axioms ConicLattice.two_lines_eq_fiber
#print axioms ConicLattice.line_diff
#print axioms ConicLattice.range_iff_empty
