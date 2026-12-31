module

public import Nilsson.Turn

/-!
# Exact cancellation of the Chern action on the primitive vector

This file combines the sparse calculation, the top-degree lemma, and the
rational construction. Only the leading class and the perturbative direction
are fixed. The two free parameters both multiply the very same line class.
-/

@[expose] public section
namespace Nilsson.Cyclic

open Finset

variable {S : Type*} [CommRing S]

theorem power_linear (w : S) (hw : w^2 = 0) (U A : S) (n : ℕ) :
    (U + A*w)^(n+1) = U^(n+1) + A*w*(((n+1:ℕ):S)*U^n) := by
  obtain ⟨r, hr⟩ := Jet.power hw hw U A 0 n
  simp only [zero_mul, mul_zero, add_zero, mul_assoc r, ← sq w, hw] at hr
  rw [hr]
  ring

theorem factor_linear (n d : ℕ) (w : S) (hw : w^2 = 0) (U c : S) :
    ∃ b : S, ∀ A : S, factor n d (U+A*w) c = factor n d U c + A*w*b := by
  refine ⟨((rank n d):S) * U^(n+d) + c*(((n+1:ℕ):S)*U^n), fun A => ?_⟩
  rw [factor, factor, show rank n d = n+d+1 by unfold rank; omega,
    power_linear w hw, power_linear w hw]
  ring

theorem edge_affine (n d : ℕ) (w : S) (hw : w^2 = 0) (U c v B B' : S) :
    ∃ x y z : S, ∀ A A' : S, edge n d U c w v A A' B B' = z + A*x + A'*y := by
  obtain ⟨b,hb⟩ := factor_linear n d w hw (U+B*v) c
  obtain ⟨b',hb'⟩ := factor_linear n d w hw (U+B'*v) (-c)
  let f := factor n d (U+B*v) c
  let g := factor n d (U+B'*v) (-c)
  refine ⟨w*b*g, w*b'*f, f*g, fun A A' => ?_⟩
  rw [edge, add_right_comm U (A*w), add_right_comm U (A'*w), hb, hb']
  change (f + A*w*b) * (g + A'*w*b') = _
  calc
    _ = f*g + A*(w*b*g) + A'*(w*b'*f) + A*A'*b*b'*w^2 := by ring
    _ = _ := by rw [hw, mul_zero, add_zero]

variable [Algebra ℚ S]
local notation "ι" => algebraMap ℚ S

/-- Scalar cancellation lifted to the actual product vector. The input O
is a three-parameter operator action. -/
theorem cancel (y v : S) (c D E h b : ℚ) (hc : 0 < c) (hy : y^2 = ι (-c))
    (hv : v ≠ 0) (hD : 0 < D) (hE : 0 < E) (hh : 0 < h)
    (hl : -(E*h) < D*b) (hu : D*b < E*h)
    (O : ℚ → ℚ → ℚ → S)
    (affine : ∀ t x z, O t x z = O t 0 0 + ι x * (O t 1 0 - O t 0 0)
      + ι z * (O t 0 1 - O t 0 0))
    (cont : ∀ x z, ∃ a b : ℚ → ℚ, ContinuousAt a 0 ∧ ContinuousAt b 0 ∧
      ∀ t, O t x z = coord y (a t) (b t) * v)
    (zero : ∀ x z, O 0 x z = (F (ι D) (ι E) y (ι x) (ι z) * coord y (-h) b + 1) * v)
    (p : ℕ) (hp : 0 < p) :
    ∃ n : ℕ, ∃ x z : ℚ, 0 < x ∧ 0 < z ∧ O (epsilon p n) x z = 0 := by
  obtain ⟨r,s,hr,hs,hrs⟩ := cont 0 0
  obtain ⟨a,g,ha,hg,hag⟩ := cont 1 0
  obtain ⟨e,f,he,hf,hef⟩ := cont 0 1
  have coeff (x z : ℚ) :
      O 0 x z = coord y (D*(x+z)*(-h) - c*(-(E*(x-z)))*b + 1)
        (D*(x+z)*b + (-(E*(x-z)))*(-h)) * v := by
    have H : F (ι D) (ι E) y (ι x) (ι z) = coord y (D*(x+z)) (-(E*(x-z))) := by
      simp only [F, coord, map_mul, map_add, map_neg, map_sub]
      ring
    rw [zero, H, coord_mul _ _ hy]
    simp only [coord, map_add, map_one]
    ring
  obtain ⟨hr₀,hs₀⟩ := coord_unique y c hc hy v hv _ _ _ _ ((hrs 0).symm.trans (coeff 0 0))
  obtain ⟨ha₀,hg₀⟩ := coord_unique y c hc hy v hv _ _ _ _ ((hag 0).symm.trans (coeff 1 0))
  obtain ⟨he₀,hf₀⟩ := coord_unique y c hc hy v hv _ _ _ _ ((hef 0).symm.trans (coeff 0 1))
  have det : 0 < (a 0-r 0)*(f 0-s 0) - (e 0-r 0)*(g 0-s 0) := by
    rw [hr₀, hs₀, ha₀, hg₀, he₀, hf₀]
    convert (show 0 < 2*D*E*(h^2+c*b^2) by positivity) using 1
    ring
  have hx : 0 < (e 0-r 0)*s 0 - (f 0-s 0)*r 0 := by
    rw [hr₀, hs₀, he₀, hf₀]
    linarith only [hu]
  have hz : 0 < (g 0-s 0)*r 0 - (a 0-r 0)*s 0 := by
    rw [hr₀, hs₀, ha₀, hg₀]
    linarith only [hl]
  obtain ⟨n,x,z,hx',hz',h₁,h₂⟩ := solve p hp (a-r) (e-r) (g-s) (f-s) r s
    (ha.sub hr) (he.sub hr) (hg.sub hs) (hf.sub hs) hr hs det hx hz
  let t := epsilon p n
  refine ⟨n,x,z,hx',hz',?_⟩
  rw [affine, hrs, hag, hef]
  calc
    _ = coord y ((a-r) t*x + (e-r) t*z + r t) ((g-s) t*x + (f-s) t*z + s t) * v := by
      simp only [coord, t, Pi.sub_apply, map_add, map_mul, map_sub]
      ring
    _ = 0 := by rw [h₁,h₂]; simp [coord]

/-- Pullbacks of H,z,w,C to the auxiliary product with m+1 factors.
The top class is nonzero by hard Lefschetz and Künneth. -/
structure Frame (S : Type*) [CommRing S] [Algebra ℚ S] (n d m : ℕ) (c : ℚ) where
  y : S
  u : S
  H : Fin (m+1) → S
  z : Fin (m+1) → S
  C : Fin (m+1) → S
  w : Fin (m+1) → S
  root : y^2 = algebraMap ℚ S (-c)
  hh : ∀ i, H i ^ (d+1)*u = 0
  hz : ∀ i, z i ^ (len n d+1) = 0
  hw : ∀ i, w i ^ 2 = 0
  hC : ∀ i, C i * u = y*(H i ^ d*u)
  hc : ∀ i, C i ^ 2 = 0
  hn : full n d H z w * u ≠ 0

def first {m : ℕ} (x p : ℚ) (i : Fin (m+1)) := if i=0 then x else p

namespace Frame

variable {n d m : ℕ} {c : ℚ} (P : Frame S n d m c)

def trial (a α L R B t x z : ℚ) :=
  perturb (finRotate _) n d a α P.H P.z P.C P.w (first x L) (first z R)
    (fun _ => B) (fun _ => B) t * P.u

theorem affine (a α L R B t x z : ℚ) :
    P.trial a α L R B t x z = P.trial a α L R B t 0 0 +
      ι x * (P.trial a α L R B t 1 0 - P.trial a α L R B t 0 0) +
      ι z * (P.trial a α L R B t 0 1 - P.trial a α L R B t 0 0) := by
  let U := ι a * P.H 0 + P.z 0 + ι t * shift P.H P.z P.w
  obtain ⟨X,Y,Z,h⟩ := edge_affine n d _ (P.hw 0) U (ι α * P.C 0)
    (P.w (finRotate _ 0)) (ι B) (ι B)
  unfold U at h
  simp only [trial, perturb, Fin.prod_univ_succ, first, ite_true, Fin.succ_ne_zero, ite_false, h,
    map_zero, map_one]
  ring

theorem trial_zero (a α L R B x z : ℚ)
    (t : ℚ) (hL : F (ι (D n d a)) (ι ((d:ℚ)*α)) P.y (ι L) (ι R) = coord P.y 1 t)
    (hB : F (ι (D n d a)) (ι ((d:ℚ)*α)) P.y (ι B) (ι B) = 1) :
    P.trial a α L R B 0 x z =
      (F (ι (D n d a)) (ι ((d:ℚ)*α)) P.y (ι x) (ι z) * (coord P.y 1 t)^m + 1) *
        (full n d P.H P.z P.w * P.u) := by
  have hD : D n d (ι a) = ι (D n d a) := by simp only [D, map_mul, map_natCast, map_pow]
  have hE : (d:S)*ι α = ι ((d:ℚ)*α) := by rw [map_mul,map_natCast]
  have hs := sparse_action (rotate_cycle (m+1)) n d (ι a) (ι α) P.y P.u P.H P.z P.C P.w
    (fun i => ι (first x L i)) (fun i => ι (first z R i)) (fun _ => ι B) (fun _ => ι B)
    P.hh P.hz P.hC P.hc P.hw
  rw [hD, hE, Fin.prod_univ_succ] at hs
  simpa only [sparse, trial, perturb, map_zero, zero_mul, add_zero, first, ite_true, ite_false,
    Fin.succ_ne_zero, hL, hB, prod_const, card_univ, Fintype.card_fin, one_pow, prod_const_one] using hs

end Frame

theorem positive_D (n d : ℕ) (a : ℚ) (ha : 0 < a) : 0 < D n d a := by
  unfold D
  have hr : 0 < rank n d := by unfold rank; omega
  have hc : 0 < (d+len n d).choose d := Nat.choose_pos (by omega)
  positivity

theorem directions (D E t : ℚ) (hD : 0 < D) (hE : 0 < E) (ht : 0 < t) (h : D*t < E)
    (y : S) :
    ∃ L R B : ℚ, 0 < L ∧ 0 < R ∧ 0 < B ∧
      F (ι D) (ι E) y (ι L) (ι R) = coord y 1 t ∧ F (ι D) (ι E) y (ι B) (ι B) = 1 := by
  let L := (E-D*t)/(2*D*E)
  let R := (E+D*t)/(2*D*E)
  let B := (2*D)⁻¹
  have h₁ : D*(L+R) = 1 := by unfold L R; field_simp; ring
  have h₂ : -(E*(L-R)) = t := by unfold L R; field_simp; ring
  have h₃ : D*(B+B) = 1 := by unfold B; field_simp; ring
  refine ⟨L, R, B, div_pos (sub_pos.mpr h) (by positivity), by unfold R; positivity,
    by unfold B; positivity, ?_, ?_⟩
  · rw [F, coord, ← h₂, ← map_add, ← map_sub, ← map_mul, ← map_mul, h₁, map_neg]
    ring
  · rw [F, ← map_add, ← map_mul, h₃, sub_self, mul_zero, zero_mul, sub_zero, map_one]

/-- Every realization on the chosen cycle length admits strictly positive
rational twists and a positive perturbation with denominator coprime to p
for which the entire paired Chern product kills the primitive vector. -/
theorem cancellation (n d : ℕ) (c a α : ℚ) (p : ℕ)
    (hd : 0 < d) (hc : 0 < c) (ha : 0 < a) (hα : 0 < α) (hp : 0 < p) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ (S : Type*) [CommRing S] [Algebra ℚ S] (P : Frame S n d m c),
      ∃ (k : ℕ) (A A' B B' : Fin (m+1) → ℚ),
        (∀ i, 0 < A i ∧ 0 < A' i ∧ 0 < B i ∧ 0 < B' i) ∧
        perturb (finRotate _) n d a α P.H P.z P.C P.w A A' B B' (epsilon p k) * P.u = 0 := by
  have hD := positive_D n d a ha
  have hE : 0 < (d:ℚ)*α := mul_pos (Nat.cast_pos.mpr hd) hα
  obtain ⟨j,t,hj,ht,h₁,h₂,h₃,h₄⟩ := opposite _ _ _ hc hD hE
  refine ⟨j+j, by omega, fun S _ _ P => ?_⟩
  obtain ⟨L,R,B,hL,hR,hB,hF,hG⟩ := directions _ _ t hD hE ht h₁ P.y
  have hzero (x z : ℚ) :=
    P.trial_zero a α L R B x z t hF hG
  simp_rw [doubled_value P.y c t P.root j] at hzero
  obtain ⟨k,x,z,hx,hz,he⟩ := cancel P.y _ _ _ _ _ _ hc P.root P.hn hD hE h₂ h₃ h₄
    (P.trial a α L R B) (P.affine a α L R B)
    (fun x z => perturbed_top _ n d a α P.H P.z P.C P.w (first x L) (first z R)
      (fun _ => B) (fun _ => B) P.u P.y c P.root P.hh P.hz P.hw P.hC)
    hzero p hp
  refine ⟨k, first x L, first z R, fun _ => B, fun _ => B, fun i => ?_, he⟩
  by_cases hi : i = 0 <;> simp [first, hi, hx, hz, hB, hL, hR]

end Nilsson.Cyclic

#print axioms Nilsson.Cyclic.cancel
#print axioms Nilsson.Cyclic.cancellation
