module

public import Nilsson.HodgeMain
public import Nilsson.Geometric

/-!
# From projective bundles to the real sign on numerical primitives

Positive codimension uses the signed primitive diagonal and the alternating
tensor calculation supplied by `sign_and_radical_from_bundles`. Codimension
zero only uses connectedness in degree zero and positivity of the volume.
-/

@[expose] public section
noncomputable section
namespace Nilsson.Hodge

variable {R S T U V K : Type*} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    [CommRing V] [Algebra ℚ R] [Field K] [CharZero K] {L : R} {k l : ℕ}

namespace ProjectiveData

/-- Theorem `main` for i > 0, including the actual numerical image,
the primitive quotient and the real scalar extensions. The coefficient
field is taken large enough for the negative rational square roots. -/
theorem numerical_sign_from_bundles
    [Algebra K R] [FiniteDimensional K R]
    {P : Square S T K} (X : ProjectiveData R P L k l) (i : ℕ) (hi : 0 < i)
    (roots : ∀ r : ℚ, r < 0 → ∃ t : K, t*t = (r:K))
    (base : SignProductData R V K X.cycles ⊤ X.trace L i k) (hbase : base.Realized)
    (double : SignProductData T U K P.low₂ P.alg₂ P.tr₂ (P.total X.ample) (i+i) ((k+l)+(k+l)))
    (hdouble : double.Realized)
    (d : Layer X.trace L k) (hA : (d.A : Set R) = X.cycles)
    (hC : (d.C : Set R) = X.complements)
    (ht : ∀ (c : K) x, X.trace (c • x) = c * X.trace x) :
    d.Main i := by
  have ha (a : d.A) : a.val ∈ X.cycles := by rw [← hA]; exact a.property
  have hc (b : R) : b ∈ d.C ↔ b ∈ X.complements := Set.ext_iff.mp hC b
  have hr : RationalTests X.trace d.A d.C :=
    fun a h b hb => X.rational a (ha ⟨a,h⟩) b ((hc b).mp hb)
  have diagonal (x : d.M.Ph) : 0 ≤ d.Q i x x ∧ (d.Q i x x = 0 → d.M.project x = 0) := by
    have hp : L^(k+1) * x.val.val = 0 :=
      congrArg Subtype.val (show d.M.rise x.val = 0 from x.property)
    obtain ⟨q,hq,hn,hz,_⟩ := X.sign_and_radical_from_bundles i hi roots base hbase
      double hdouble x.val.val (ha x.val) hp
    rw [d.Q_apply, hq, rationalPart_cast, d.M.project_zero]
    exact ⟨hn, fun he b hb => hz.mp he b ((hc b).mp hb)⟩
  exact d.main_of_diagonal i hr (finite_numerical _ _ _ hr ht)
    (fun x => (diagonal x).1) (fun x => (diagonal x).2)

end ProjectiveData

namespace Layer

variable {tr : R →+ K} (d : Layer tr L k)

/-- Degree zero. The top power of L has positive rational trace.
The degree-zero cycle space is spanned by the unit. -/
theorem codimension_zero (hr : RationalTests tr d.A d.C)
    (h1 : (1:R) ∈ d.A) (hA : ∀ a : d.A, ∃ r : ℚ, a.val = r • (1:R))
    (htop : L^(k+1) = 0) (v : ℚ) (hv : 0 < v) (hvol : tr (L^k) = (v:K)) :
    d.Main 0 ∧ Positive (M := d.M.Pn) (d.M.primitiveForm (d.B 0)) ∧
      Positive (M := d.M.Ph) (d.Q 0) := by
  let f := LinearMap.toSpanSingleton ℚ d.A ⟨1,h1⟩
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨r,hr⟩ := hA a
    exact ⟨r, Subtype.ext hr.symm⟩
  let : FiniteDimensional ℚ d.A := Module.Finite.of_surjective f hf
  have hs (a : d.A) (r : ℚ) (he : a.val = r • (1:R)) :
      d.B 0 (d.M.low.mkQ a) (d.M.low.mkQ a) = r^2*v := by
    rw [d.B_mk, he, mul_smul_comm, mul_one, smul_mul_assoc, one_mul, map_rat_smul tr,
      map_rat_smul tr, map_smul (rationalPart K), map_smul (rationalPart K), hvol, rationalPart_cast, pow_zero, one_mul,
      smul_eq_mul, smul_eq_mul]
    ring
  have hpos (a : d.A) (ha : a ≠ 0) : 0 < d.B 0 (d.M.low.mkQ a) (d.M.low.mkQ a) := by
    obtain ⟨r,he⟩ := hA a
    have hn : r ≠ 0 := fun h => ha (Subtype.ext (by rw [he,h,zero_smul]; rfl))
    rw [hs a r he]
    exact mul_pos (sq_pos_of_ne_zero hn) hv
  have hl : d.M.low = ⊥ := by
    apply bot_unique
    intro a ha
    rw [Submodule.mem_bot]
    by_contra hn
    have hp := hpos a hn
    rw [show d.M.low.mkQ a = 0 from (Submodule.Quotient.mk_eq_zero _).mpr ha] at hp
    change 0 < d.B 0 0 0 at hp
    rw [map_zero] at hp
    exact lt_irrefl _ hp
  have m : d.Main 0 := by
    apply d.main_of_diagonal 0 hr (Module.Finite.of_surjective d.M.low.mkQ d.M.low.mkQ_surjective)
    · intro x
      obtain ⟨r,he⟩ := hA x.val
      exact (hs x.val r he).symm ▸ mul_nonneg (sq_nonneg r) hv.le
    · intro x hx
      by_cases h : x.val = 0
      · rw [show x = 0 from Subtype.ext h, map_zero]
      exact False.elim ((hpos x.val h).ne' hx)
  have hu : d.faithfulImage := by
    intro a _
    apply Subtype.ext
    change L^(k+1) * a.val = 0
    rw [htop, zero_mul]
  exact ⟨m, m.cor (Or.inr hu), m.homological hl⟩

end Layer
end Nilsson.Hodge

#print axioms Nilsson.Hodge.ProjectiveData.numerical_sign_from_bundles
#print axioms Nilsson.Hodge.Layer.codimension_zero
