module

public import Nilsson.GoldSquare
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Duality of the ramified four-corner lattice

Compute the normalized Weil form on the graph of C as in (S2).
For the converse to integrality we use the eight generators of (S1)
as probes, recovering all coefficient and carry conditions directly.
This avoids any covolume or determinant hypotheses on O.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Goldfeld
open Corner

variable {K : Type*} [Field K] [CharZero K] {O : Subring K} {u : K}

/-- The sum Weil form divided by the unit [1,π]. -/
def weil (x y : Square K) : K :=
  (x c00).1 * (y c00).2 - (x c00).2 * (y c00).1 +
  ((x c10).1 * (y c10).2 - (x c10).2 * (y c10).1) +
  ((x c01).1 * (y c01).2 - (x c01).2 * (y c01).1) +
  ((x c11).1 * (y c11).2 - (x c11).2 * (y c11).1)

/-- Multiplication by (1 + π)/π³ for i=0 and by 1/π³ for i=1. -/
def C (u : K) (y : Square K) : Square K
  | c00 => (((y c00).2 + (y c00).1) / (2*u),
      ((y c00).1 + 2*u*(y c00).2) / (4*u^2))
  | c10 => ((y c10).2 / (2*u), (y c10).1 / (4*u^2))
  | c01 => (((y c01).2 + (y c01).1) / (2*u),
      ((y c01).1 + 2*u*(y c01).2) / (4*u^2))
  | c11 => ((y c11).2 / (2*u), (y c11).1 / (4*u^2))

/-- Numerator on the right of (S2). -/
def numerator (u : K) (x y : Square K) : K :=
  (x c00).1 * (y c00).1 + (x c10).1 * (y c10).1 +
  (x c01).1 * (y c01).1 + (x c11).1 * (y c11).1 -
  2*u * ((x c00).2 * (y c00).2 + (x c10).2 * (y c10).2 +
      (x c01).2 * (y c01).2 + (x c11).2 * (y c11).2) +
  2*u * ((x c00).1 * (y c00).2 - (x c00).2 * (y c00).1 +
      (x c01).1 * (y c01).2 - (x c01).2 * (y c01).1)

theorem S2 (hu : u ≠ 0) (x y : Square K) :
    weil x (C u y) = numerator u x y / (4*u^2) := by
  simp only [weil, C, numerator]
  field_simp
  ring

theorem C_surjective (hu : u ≠ 0) (hn : 1 - 2*u ≠ 0) :
    Function.Surjective (C u) := by
  intro y
  let z : Square K
    | c00 => ((4*u^2*((y c00).2 - (y c00).1)) / (1 - 2*u),
        (2*u*(y c00).1 - 4*u^2*(y c00).2) / (1 - 2*u))
    | c10 => (4*u^2*(y c10).2, 2*u*(y c10).1)
    | c01 => ((4*u^2*((y c01).2 - (y c01).1)) / (1 - 2*u),
        (2*u*(y c01).1 - 4*u^2*(y c01).2) / (1 - 2*u))
    | c11 => (4*u^2*(y c11).2, 2*u*(y c11).1)
  refine ⟨z, ?_⟩
  funext i
  cases i <;> apply Prod.ext <;> simp only [C, z] <;> field_simp [hn] <;> ring_nf
  all_goals have hn' : 1 - u * 2 ≠ 0 := by rwa [mul_comm u 2]
  all_goals
    field_simp [hn']
    ring

namespace Probe

/- Values of u²[x,Cy] against the eight parameter vectors of (S1). -/
def A (u : K) (y : Square K) :=
  ((y c00).1 + (y c10).1 + (y c01).1 + (y c11).1 +
    2*u*((y c00).2 + (y c01).2)) / 4
def B (u : K) (y : Square K) :=
  -u*((y c00).2 + (y c10).2 + (y c01).2 + (y c11).2 + (y c00).1 + (y c01).1) / 2
def D (y : Square K) := ((y c10).1 + (y c11).1) / 2
def E (u : K) (y : Square K) := -u*(y c10).2
def F (u : K) (y : Square K) := ((y c01).1 + (y c11).1) / 2 + u*(y c01).2
def G (u : K) (y : Square K) := ((y c11).1 - u*((y c01).2 + (y c11).2 + (y c01).1)) / 2
def H (u : K) (y : Square K) := -u*(y c11).2
def J (y : Square K) := (y c11).1

theorem expand (y : Square K) (u a b c d e f g h : K) :
    numerator u (corners a b c d e f g h) y / 4 =
      a * A u y + b * B u y + c * D y + d * E u y +
      e * F u y + f * G u y + g * H u y + h * J y := by
  simp only [numerator, corners, A, B, D, E, F, G, H, J]
  ring

structure Integral (O : Subring K) (u : K) (y : Square K) : Prop where
  a : A u y ∈ O
  b : B u y ∈ O
  c : D y ∈ O
  d : E u y ∈ O
  e : F u y ∈ O
  f : G u y ∈ O
  g : H u y ∈ O
  h : J y ∈ O

theorem integral_iff (y : Square K) :
    Integral O u y ↔ ∀ x : Square K, S1 O x → numerator u x y / 4 ∈ O := by
  constructor
  · intro ht x hx
    obtain ⟨a, ha, b, hb, c, hc, d, hd, e, he, f, hf, g, hg, h, hh, rfl⟩ :=
      hx.coordinates
    rw [expand]
    exact O.add_mem (O.add_mem (O.add_mem (O.add_mem
      (O.add_mem (O.add_mem (O.add_mem (O.mul_mem ha ht.a) (O.mul_mem hb ht.b))
      (O.mul_mem hc ht.c)) (O.mul_mem hd ht.d)) (O.mul_mem he ht.e))
      (O.mul_mem hf ht.f)) (O.mul_mem hg ht.g)) (O.mul_mem hh ht.h)
  · intro h
    have q := fun {a b c d e f g t : K} (ha : a ∈ O) (hb : b ∈ O) (hc : c ∈ O)
      (hd : d ∈ O) (he : e ∈ O) (hf : f ∈ O) (hg : g ∈ O) (ht : t ∈ O) =>
        h _ (corners_mem ha hb hc hd he hf hg ht)
    have z := O.zero_mem
    have o := O.one_mem
    constructor
    · simpa only [expand, one_mul, zero_mul, add_zero, zero_add] using q o z z z z z z z
    · simpa only [expand, one_mul, zero_mul, add_zero, zero_add] using q z o z z z z z z
    · simpa only [expand, one_mul, zero_mul, add_zero, zero_add] using q z z o z z z z z
    · simpa only [expand, one_mul, zero_mul, add_zero, zero_add] using q z z z o z z z z
    · simpa only [expand, one_mul, zero_mul, add_zero, zero_add] using q z z z z o z z z
    · simpa only [expand, one_mul, zero_mul, add_zero, zero_add] using q z z z z z o z z
    · simpa only [expand, one_mul, zero_mul, add_zero, zero_add] using q z z z z z z o z
    · simpa only [expand, one_mul, zero_mul, add_zero, zero_add] using q z z z z z z z o


/-- The difficult half-coefficients in the Gram form are (1 ± u)/2. -/
theorem of_S1 (hu : Ramified O u) {y : Square K} (hy : S1 O y) :
    Integral O u y := by
  obtain ⟨a, ha, b, hb, c, hc, d, hd, e, he, f, hf, g, hg, h, hh, rfl⟩ :=
    hy.coordinates
  have two := ofNat_mem O 2
  have one := O.one_mem
  have uo := hu.integral
  have odd := hu.odd
  constructor
  · have hm : a + u*b + c + e + ((u-1)/2+1)*f + h ∈ O := by
      repeat' first | assumption | apply O.add_mem | apply O.mul_mem
    convert hm using 1
    simp only [A, corners]
    ring
  · have hm : -u*(a + 2*b + d + e + f + g) ∈ O := by
      repeat' first | assumption | apply O.add_mem | apply O.mul_mem | apply O.neg_mem
    convert hm using 1
    simp only [B, corners]
    ring
  · have hm : a + 2*c + e + f + 2*h ∈ O := by
      repeat' first | assumption | apply O.add_mem | apply O.mul_mem
    convert hm using 1
    simp only [D, corners]
    ring
  · exact O.mul_mem (O.neg_mem uo) (hy.integral c10).2
  · have hm : a + u*b + c + 2*e + (u+1)*f + 2*h ∈ O := by
      repeat' first | assumption | apply O.add_mem | apply O.mul_mem
    convert hm using 1
    simp only [F, corners]
    ring
  · have hm : -((u-1)/2)*a - u*b + c + (1-u)*(e+f) - u*g + 2*h ∈ O := by
      repeat' first | assumption | apply O.add_mem | apply O.mul_mem | apply O.neg_mem |
        apply O.sub_mem
    convert hm using 1
    simp only [G, corners]
    ring
  · exact O.mul_mem (O.neg_mem uo) (hy.integral c11).2
  · exact (hy.integral c11).1


omit [CharZero K] in
private theorem recover (hu : Ramified O u) {a b : K}
    (hp : a + 2*u*b ∈ O) (hq : a + b ∈ O) : a ∈ O ∧ b ∈ O := by
  have hb : b ∈ O := by
    have eq : b = (1-2*u)⁻¹ * (a + b - (a + 2*u*b)) := by
      rw [show a+b-(a+2*u*b) = (1-2*u)*b by ring, inv_mul_cancel_left₀ hu.norm]
    exact eq.symm ▸ O.mul_mem hu.invNorm (O.sub_mem hq hp)
  exact ⟨by simpa only [add_sub_cancel_right] using O.sub_mem hq hb, hb⟩

omit [CharZero K] in
private theorem recover_b (hu : Ramified O u) {b : K} (hb : -u*b ∈ O) : b ∈ O := by
  simpa only [neg_mul, mul_neg, neg_neg, inv_mul_cancel_left₀ hu.unit] using
    O.mul_mem (O.neg_mem hu.inv) hb

/-- None of the eight entries is assumed integral on the dual side. -/
theorem Integral.entries (hu : Ramified O u) {y : Square K} (p : Integral O u y) :
    ∀ i, (y i).1 ∈ O ∧ (y i).2 ∈ O := by
  have h2 := ofNat_mem O 2
  have h4 := ofNat_mem O 4
  have a11 : (y c11).1 ∈ O := p.h
  have b11 : (y c11).2 ∈ O := recover_b hu p.g
  have b10 : (y c10).2 ∈ O := recover_b hu p.d
  have a10 : (y c10).1 ∈ O := by
    convert O.sub_mem (O.mul_mem h2 p.c) a11 using 1
    unfold D
    ring
  have i01 : (y c01).1 ∈ O ∧ (y c01).2 ∈ O := by
    apply recover hu
    · convert O.sub_mem (O.mul_mem h2 p.e) a11 using 1
      unfold F
      ring
    · convert O.sub_mem (O.mul_mem hu.inv (O.sub_mem a11 (O.mul_mem h2 p.f))) b11 using 1
      unfold G
      rw [show (y c11).1 - 2 * (((y c11).1 - u*((y c01).2 + (y c11).2 + (y c01).1))/2) =
        u*((y c01).2 + (y c11).2 + (y c01).1) by ring, inv_mul_cancel_left₀ hu.unit]
      ring
  have i00 : (y c00).1 ∈ O ∧ (y c00).2 ∈ O := by
    apply recover hu
    · convert O.sub_mem (O.sub_mem (O.sub_mem (O.sub_mem (O.mul_mem h4 p.a) a10)
        i01.1) a11) (O.mul_mem (O.mul_mem h2 hu.integral) i01.2) using 1
      unfold A
      ring
    · convert O.sub_mem (O.sub_mem (O.sub_mem (O.sub_mem
        (O.mul_mem (O.neg_mem hu.inv) (O.mul_mem h2 p.b)) b10) i01.2) b11) i01.1 using 1
      unfold B
      field_simp [hu.unit]
      ring
  intro i
  cases i
  · exact i00
  · exact ⟨a10, b10⟩
  · exact i01
  · exact ⟨a11, b11⟩


/-- The diagonal tests also recover the mod-four carry condition. -/
theorem Integral.to_S1 (hu : Ramified O u) {y : Square K} (p : Integral O u y) :
    S1 O y := by
  have iy := p.entries hu
  have a00 := (iy c00).1
  have a11 := (iy c11).1
  have b00 := (iy c00).2
  have b01 := (iy c01).2
  have b11 := (iy c11).2
  have up := O.add_mem hu.odd O.one_mem
  have r : ((y c00).1 + (y c01).1) / 2 ∈ O := by
    convert O.sub_mem (O.sub_mem (O.mul_mem (ofNat_mem O 2) p.a) p.c)
      (O.mul_mem hu.integral (O.add_mem b00 b01)) using 1
    unfold A D
    ring
  have s : ((y c01).1 + (y c11).1) / 2 ∈ O := by
    convert O.sub_mem p.e (O.mul_mem hu.integral b01) using 1
    unfold F
    ring
  have h1 : ((y c11).2 - (y c01).2) / 2 ∈ O := by
    convert O.mul_mem hu.inv (O.add_mem (O.sub_mem (O.add_mem p.f (O.mul_mem hu.integral s))
      (O.mul_mem up a11)) (O.mul_mem hu.integral b11)) using 1
    unfold G
    field_simp [hu.unit]
    ring
  refine ⟨iy, ?_, ?_, ?_, ?_, h1, ?_⟩
  · convert O.sub_mem (O.add_mem (O.sub_mem p.c s) r) a00 using 1
    unfold V₀ D
    ring
  · convert O.sub_mem a11 s using 1
    unfold V₁
    ring
  · convert O.sub_mem r a00 using 1
    ring
  · convert O.sub_mem (O.sub_mem (O.sub_mem (O.sub_mem
      (O.mul_mem (O.neg_mem hu.inv) p.b) r) b00) b01) h1 using 1
    unfold B
    field_simp [hu.unit]
    ring
  · convert O.sub_mem (O.sub_mem (O.add_mem (O.sub_mem (O.sub_mem p.a p.c) s) a11)
      (O.mul_mem hu.odd b01)) (O.mul_mem up b00) using 1
    unfold V₁ V₀ D A
    ring

end Probe

/-- Duality on a single component. In the reverse direction y is an arbitrary
rational square. Only the pairing integrality is postulated. -/
theorem duality (hu : Ramified O u) (y : Square K) :
    (∀ x : Square K, S1 O x → weil x (C u y) ∈ O) ↔ S1 O y := by
  constructor
  · intro h
    apply Probe.Integral.to_S1 hu
    apply (Probe.integral_iff y).mpr
    intro x hx
    convert O.mul_mem (O.mul_mem hu.integral hu.integral) (h x hx) using 1
    rw [S2 hu.unit]
    field_simp [hu.unit]
  · intro hy x hx
    have h := (Probe.integral_iff y).mp (Probe.of_S1 hu hy) x hx
    rw [S2 hu.unit]
    convert O.mul_mem h (O.mul_mem hu.inv hu.inv) using 1
    field_simp [hu.unit]

/-- Statement Cℒ = ℒ♯ for a single component. -/
theorem image_eq_dual (hu : Ramified O u) :
    C u '' (lattice O : Set (Square K)) =
      {y : Square K | ∀ x ∈ lattice O, weil x y ∈ O} := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (duality hu z).mpr hz
  · obtain ⟨z, rfl⟩ := C_surjective hu.unit hu.norm y
    intro hy
    exact ⟨z, (duality hu z).mp hy, rfl⟩


/-- The full lattice for any old regular fiber, including a singleton. -/
def regularLattice (O : Subring K) (G : Type*) : Submodule O (G → Square K) where
  carrier := {x | ∀ i, S1 O (x i)}
  add_mem' := fun hx hy i => S1.add (hx i) (hy i)
  smul_mem' := fun c _ hx i => S1.smul (hx i) c
  zero_mem' := fun _ => (lattice O).zero_mem

variable {G : Type*}

def regularC (u : K) (x : G → Square K) : G → Square K := fun i => C u (x i)

def sumWeil [Fintype G] (x y : G → Square K) : K := ∑ i, weil (x i) (y i)

/-- Full duality of (S1) for the normalized sum Weil form, without any
componentwise hypothesis on the dual element. -/
theorem regular_image_eq_dual [Fintype G] (hu : Ramified O u) :
    regularC u '' (regularLattice O G : Set (G → Square K)) =
      {y : G → Square K | ∀ x ∈ regularLattice O G, sumWeil x y ∈ O} := by
  classical
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩ x hx
    change ∀ i, S1 O (x i) at hx
    change ∀ i, S1 O (z i) at hz
    exact O.sum_mem (fun i _ => (duality hu (z i)).mpr (hz i) (x i) (hx i))
  · intro h
    change ∀ x ∈ regularLattice O G, sumWeil x y ∈ O at h
    have coord (i : G) : ∃ z, S1 O z ∧ C u z = y i := by
      have hy : y i ∈ C u '' (lattice O : Set (Square K)) := by
        rw [image_eq_dual hu]
        intro v hv
        let x : G → Square K := fun j => if j = i then v else 0
        have hx : x ∈ regularLattice O G := by
          intro j
          by_cases hj : j = i
          · simpa only [x, ite_eq_left hj] using (show S1 O v from hv)
          · simpa only [x, ite_eq_right hj] using (show S1 O 0 from (lattice O).zero_mem)
        have eq : sumWeil x y = weil v (y i) := by
          unfold sumWeil
          rw [Finset.sum_eq_single i]
          · simp [x]
          · intro j _ hj
            simp [x, hj, weil]
          · simp
        exact eq ▸ h x hx
      exact hy
    choose z hz he using coord
    exact ⟨z, hz, funext he⟩

end Nilsson.Goldfeld
end

