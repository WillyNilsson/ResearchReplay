module

public import Nilsson.AffineParameters

/-!
The integral homology lattice inside rational homology. We compute the
preimages of the rational filtered-lifting subspaces under change of
coefficients and exhibit the primitive final diagonal and its multiples.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine

variable {m r : ℕ}

def toRat (X : Normal ℤ m) : Normal ℚ m := fun p => (X p : ℚ)

theorem fill_toRat (X : Normal ℤ m) (p : Pos m) :
    fill (toRat X) p = ((fill X p : ℤ) : ℚ) := by
  rw [fill,fill]
  split <;> simp [toRat]

def rationalize (q : TangentH1 ℤ m) : TangentH1 ℚ m :=
  (normalEquiv ℚ m).symm (toRat (normalEquiv ℤ m q))

@[simp] theorem rationalize_normal (q : TangentH1 ℤ m) :
    normalEquiv ℚ m (rationalize q) = toRat (normalEquiv ℤ m q) :=
  (normalEquiv ℚ m).apply_symm_apply _

theorem rationalize_injective : Function.Injective (rationalize (m := m)) := by
  intro q q' h
  have he := congrArg (normalEquiv ℚ m) h
  rw [rationalize_normal,rationalize_normal] at he
  apply (normalEquiv ℤ m).injective
  funext p
  exact Int.cast_injective (α := ℚ) (congrFun he p)

def castCycle (A : cycles ℤ m) : cycles ℚ m :=
  ⟨fun p => (A.val p : ℚ),fun i hi => by simp only [A.property i hi,Int.cast_zero]⟩

theorem rationalize_mk (A : cycles ℤ m) :
    rationalize (Submodule.Quotient.mk A) = Submodule.Quotient.mk (castCycle A) := by
  apply (normalEquiv ℚ m).injective
  rw [rationalize_normal,normalEquiv_mk,normalEquiv_mk]
  rfl

theorem onPage_toRat (X : Normal ℤ m) : OnPage r (toRat X) ↔ OnPage r X := by
  have e : Compatible (toRat X) ↔ Compatible X := by
    simp [Compatible,dn,bn,fill_toRat]
  constructor
  · intro h
    exact ⟨e.mp h.mixed,fun j t => by simpa [Jn,fill_toRat] using h.symmetric j t,
      fun j t h' => by simpa [Jn,fill_toRat] using h.support j t h'⟩
  intro h
  exact ⟨e.mpr h.mixed,fun j t => by simpa [Jn,fill_toRat] using h.symmetric j t,
    fun j t h' => by simpa [Jn,fill_toRat] using h.support j t h'⟩

theorem integral_page_iff (hr : 2 ≤ r) (q : TangentH1 ℤ m) :
    q ∈ pageSpace ℤ m r ↔ ClassLift (· ∈ filtration m r) (rationalize q) := by
  rw [← pageSpace_lift hr,pageSpace_iff,pageSpace_iff,rationalize_normal,onPage_toRat]

theorem integral_whole_iff (q : TangentH1 ℤ m) :
    q ∈ wholeSpace ℤ m ↔ ClassLift (· = 0) (rationalize q) := by
  rw [← wholeSpace_lift,wholeSpace,wholeSpace,pageSpace_iff,pageSpace_iff,
    rationalize_normal,onPage_toRat]

theorem integral_wave_iff (τ : Fin m → ℝ) (q : TangentH1 ℤ m) :
    q ∈ wholeSpace ℤ m ↔ WaveTest τ (toRat (normalEquiv ℤ m q)) ∧
      ∀ j t, Jn (normalEquiv ℤ m q) j t = 0 := by
  rw [integral_whole_iff,whole_wave_iff τ,rationalize_normal]
  simp [Jn,fill_toRat]

def lastPos (j : Fin m) (hj : j.val+1 = m) : FreePos m :=
  ⟨(g j,g j),(kept_gg _ _).mpr (.inr hj)⟩

def generator (j : Fin m) (hj : j.val+1 = m) : TangentH1 ℤ m :=
  (normalEquiv ℤ m).symm (Pi.single (lastPos j hj) 1)

theorem generator_primitive (j : Fin m) (hj : j.val+1 = m) :
    ∃ ℓ : TangentH1 ℤ m →ₗ[ℤ] ℤ, ℓ (generator j hj) = 1 := by
  refine ⟨(LinearMap.proj (lastPos j hj)).comp (normalEquiv ℤ m).toLinearMap,?_⟩
  simp [generator]

theorem generator_horizontal (j : Fin m) (hj : j.val+1 = m) (c : ℤ) (a b : Fin m) :
    Jn (normalEquiv ℤ m (c • generator j hj)) a b =
      if a = j ∧ b = j then c else 0 := by
  rw [map_smul,generator,LinearEquiv.apply_symm_apply,Jn,fill]
  split
  · simp [Pi.single_apply,Subtype.ext_iff,lastPos,g]
  next h =>
    rw [ite_eq_right]
    rintro ⟨rfl,rfl⟩
    exact h ((kept_gg _ _).mpr (.inr hj))

theorem generator_compatible (j : Fin m) (hj : j.val+1 = m) (c : ℤ) :
    Compatible (normalEquiv ℤ m (c • generator j hj)) := by
  intro a i hi
  rw [map_smul,generator,LinearEquiv.apply_symm_apply,dn,bn,fill,fill,
    dite_eq_left ((kept_gk a i).mpr hi),dite_eq_left (kept_kg i a)]
  simp [Subtype.ext_iff,lastPos,g,k]

theorem generator_survival (j : Fin m) (hj : j.val+1 = m) (c : ℤ) (hc : c ≠ 0) :
    c • generator j hj ∈ pageSpace ℤ m r ↔ r ≤ m := by
  rw [pageSpace_iff]
  have e : depth j j = m := by simp [depth,bottom,hj]
  constructor
  · intro h
    by_contra! h'
    have hz := h.support j j (by omega)
    rw [generator_horizontal,ite_eq_left ⟨rfl,rfl⟩] at hz
    exact hc hz
  intro hr
  refine ⟨generator_compatible j hj c,?_,?_⟩
  · intro a b
    rw [generator_horizontal,generator_horizontal]; simp only [and_comm]
  intro a b hab
  rw [generator_horizontal,ite_eq_right]
  rintro ⟨rfl,rfl⟩
  omega

theorem integral_late (j : Fin m) (hj : j.val+1 = m) (hm : 2 ≤ m)
    (c : ℤ) (hc : c ≠ 0) (τ : Fin m → ℝ) (hτ : IrrationalParams τ) :
    let q := rationalize (c • generator j hj)
    WaveTest τ (normalEquiv ℚ m q) ∧ ¬ ClassLift (· = 0) q ∧
      ∀ r ≥ 2, ClassLift (· ∈ filtration m r) q ↔ r ≤ m := by
  dsimp only
  constructor
  · rw [← wave_class_iff _ hτ,← integral_page_iff le_rfl,generator_survival _ _ _ hc]
    exact hm
  constructor
  · rw [← integral_whole_iff,wholeSpace,generator_survival _ _ _ hc]
    omega
  intro r hr
  rw [← integral_page_iff hr,generator_survival _ _ _ hc]

end Nilsson.Affine
