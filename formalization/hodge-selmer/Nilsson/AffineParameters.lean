module

public import Nilsson.AffineIndices
public import Mathlib.RingTheory.Finiteness.Prod

/-!
Independent coordinates for all pages. The parameterization uses no
division, so it also computes the integral lattice cut out by these
coordinate equations.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine

variable {m r : ℕ} {R : Type*} [CommRing R]

abbrev Parameters (R : Type*) (m r : ℕ) :=
  ((Fin m × Fin m → R) × (Fin m → R)) × (Upper m r → R)

def symmetricPart (Y : Upper m r → R) (j t : Fin m) :=
  let p := (min j t,max j t)
  if hp : eligible r p then Y ⟨p,hp⟩ else 0

theorem symmetric_add (Y Z : Upper m r → R) (j t : Fin m) :
    symmetricPart (Y+Z) j t = symmetricPart Y j t + symmetricPart Z j t := by
  simp only [symmetricPart]; split <;> simp

theorem symmetric_smul (c : R) (Y : Upper m r → R) (j t : Fin m) :
    symmetricPart (c • Y) j t = c • symmetricPart Y j t := by
  simp only [symmetricPart]; split <;> simp

theorem symmetricPart_comm (Y : Upper m r → R) (j t : Fin m) :
    symmetricPart Y j t = symmetricPart Y t j := by
  unfold symmetricPart
  rw [min_comm j t,max_comm j t]

theorem symmetricPart_upper (Y : Upper m r → R) (j t : Fin m) (h : j ≤ t) :
    symmetricPart Y j t = if hp : eligible r (j,t) then Y ⟨(j,t),hp⟩ else 0 := by
  simp [symmetricPart,min_eq_left h,max_eq_right h]

theorem symmetricPart_support (Y : Upper m r → R) (j t : Fin m) (h : depth j t < r) :
    symmetricPart Y j t = 0 := by
  rcases le_total j t with hj|ht
  · rw [symmetricPart_upper _ _ _ hj,dite_eq_right]
    exact fun hp => h.not_ge hp.2.2.1
  rw [symmetricPart_comm,symmetricPart_upper _ _ _ ht,dite_eq_right]
  exact fun hp => h.not_ge hp.2.2.2

def rawParam (Y : Parameters R m r) : Cells R m
  | (.inl j,.inl t) => symmetricPart Y.2 j t
  | (.inl j,.inr i) => Y.1.1 (i,j)
  | (.inr i,.inl j) => Y.1.1 (i,j)
  | (.inr i,.inr _) => Y.1.2 i

def paramMap (R : Type*) [CommRing R] (m r : ℕ) : Parameters R m r →ₗ[R] Normal R m where
  toFun := fun Y p => rawParam Y p.val
  map_add' := by
    intro Y Z
    funext p
    rcases p with ⟨⟨j|j,t|t⟩,_⟩
    · exact symmetric_add _ _ _ _
    all_goals rfl
  map_smul' := by
    intro c Y
    funext p
    rcases p with ⟨⟨j|j,t|t⟩,_⟩
    · exact symmetric_smul _ _ _ _
    all_goals rfl

theorem fill_param (Y : Parameters R m r) (p : Pos m) (hp : kept p) :
    fill (paramMap R m r Y) p = rawParam Y p := by
  rw [fill,dite_eq_left hp]
  rfl

theorem param_J (Y : Parameters R m r) (j t : Fin m) :
    Jn (paramMap R m r Y) j t = symmetricPart Y.2 j t := by
  by_cases h : kept (g j,g t)
  · exact fill_param Y _ h
  rw [Jn,fill,dite_eq_right h]
  have e : j = t := by rw [kept_gg] at h; omega
  subst t
  rw [symmetricPart_upper _ _ _ le_rfl,dite_eq_right]
  exact fun hp => h hp.2.1

theorem param_onPage (Y : Parameters R m r) : OnPage r (paramMap R m r Y) := by
  constructor
  · intro j i hi
    rw [dn,bn,fill_param Y _ ((kept_gk _ _).mpr hi),fill_param Y _ (kept_kg i j)]
    rfl
  · intro j t
    rw [param_J,param_J,symmetricPart_comm]
  intro j t h
  rw [param_J,symmetricPart_support _ _ _ h]

def first (i : Fin m) : Fin m := ⟨0,Nat.zero_lt_of_lt i.isLt⟩

def takeParameters (r : ℕ) (X : Normal R m) : Parameters R m r :=
  ((fun ij => bn X ij.1 ij.2,fun i => fill X (k i,k (first i))),
   fun p => Jn X p.val.1 p.val.2)

theorem param_left (Y : Parameters R m r) : takeParameters r (paramMap R m r Y) = Y := by
  apply Prod.ext
  · apply Prod.ext
    · funext p
      exact fill_param Y _ (kept_kg p.1 p.2)
    funext i
    exact fill_param Y _ ((kept_kk i (first i)).mpr rfl)
  funext p
  change Jn (paramMap _ _ _ Y) p.val.1 p.val.2 = _
  rw [param_J,symmetricPart_upper _ _ _ p.property.1,dite_eq_left p.property]

theorem param_upper (X : Normal R m) (hX : OnPage r X) (j t : Fin m) (hj : j ≤ t) :
    symmetricPart (takeParameters r X).2 j t = Jn X j t := by
  rw [symmetricPart_upper _ _ _ hj]
  split
  · rfl
  next hp =>
    by_contra hn
    have hz : Jn X j t ≠ 0 := Ne.symm hn
    have hk : kept (g j,g t) := by
      by_contra he
      apply hz
      rw [Jn,fill,dite_eq_right he]
    exact hp ⟨hj,hk,le_of_not_gt fun h => hz (hX.support _ _ h),
      le_of_not_gt fun h => hz ((hX.symmetric j t).trans (hX.support _ _ h))⟩

theorem param_right (X : Normal R m) (hX : OnPage r X) :
    paramMap R m r (takeParameters r X) = X := by
  funext p
  have he : X p = fill X p.val := by rw [fill,dite_eq_left p.property]
  rw [he]
  rcases p with ⟨⟨j|j,t|t⟩,hp⟩
  · change symmetricPart (takeParameters r X).2 j t = Jn X j t
    rcases le_total j t with hj|ht
    · exact param_upper X hX j t hj
    rw [symmetricPart_comm,hX.symmetric j t,param_upper X hX t j ht]
  · exact (hX.mixed j t hp).symm
  · rfl
  · have et : t = first j := Fin.ext ((kept_kk j t).mp hp)
    subst t
    rfl

def pageMap (R : Type*) [CommRing R] (m r : ℕ) :
    Parameters R m r →ₗ[R] TangentH1 R m :=
  (normalEquiv R m).symm.toLinearMap.comp (paramMap R m r)

theorem pageMap_inj (R : Type*) [CommRing R] (m r : ℕ) :
    Function.Injective (pageMap R m r) := by
  intro Y Z e
  have he : paramMap _ _ _ Y = paramMap _ _ _ Z := (normalEquiv R m).symm.injective e
  rw [← param_left Y,he,param_left]

def pageSpace (R : Type*) [CommRing R] (m r : ℕ) : Submodule R (TangentH1 R m) :=
  LinearMap.range (pageMap R m r)

theorem pageSpace_iff (q : TangentH1 R m) :
    q ∈ pageSpace R m r ↔ OnPage r (normalEquiv R m q) := by
  constructor
  · rintro ⟨Y,rfl⟩
    rw [pageMap,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
    exact param_onPage Y
  intro h
  refine ⟨takeParameters r (normalEquiv R m q),?_⟩
  rw [pageMap,LinearMap.comp_apply,LinearEquiv.coe_coe,param_right _ h,
    LinearEquiv.symm_apply_apply]

theorem pageSpace_lift (hr : 2 ≤ r) (q : TangentH1 ℚ m) :
    q ∈ pageSpace ℚ m r ↔ ClassLift (· ∈ filtration m r) q := by
  rw [pageSpace_iff,class_page_iff hr]

def pageEquiv (R : Type*) [CommRing R] (m r : ℕ) :
    Parameters R m r ≃ₗ[R] pageSpace R m r :=
  LinearEquiv.ofInjective _ (pageMap_inj R m r)

theorem page_free (R : Type*) [CommRing R] (m r : ℕ) :
    Module.Free R (pageSpace R m r) := Module.Free.of_equiv (pageEquiv R m r)

theorem page_rank (R : Type*) [CommRing R] [StrongRankCondition R] (m : ℕ) (hr : 2 ≤ r) :
    Module.finrank R (pageSpace R m r) = m^2 + m + (if r ≤ m then 1 else 0)
      + (m+2-2*r).choose 2 := by
  rw [← (pageEquiv R m r).finrank_eq]
  unfold Parameters
  rw [Module.finrank_prod (R := R),Module.finrank_prod (R := R)]
  simp only [Module.finrank_pi,Fintype.card_prod,
    Fintype.card_fin,upper_card m hr,sq,add_assoc]

abbrev wholeSpace (R : Type*) [CommRing R] (m : ℕ) := pageSpace R m (m+2)

theorem wholeSpace_iff (q : TangentH1 R m) :
    q ∈ wholeSpace R m ↔ Whole (normalEquiv R m q) := by
  rw [wholeSpace,pageSpace_iff]
  generalize normalEquiv R m q = X
  constructor
  · intro h
    exact ⟨h.mixed,fun j t => h.support j t (by unfold depth; omega)⟩
  rintro ⟨hm,hz⟩
  exact ⟨hm,fun j t => (hz j t).trans (hz t j).symm,fun j t _ => hz j t⟩

theorem wholeSpace_lift (q : TangentH1 ℚ m) :
    q ∈ wholeSpace ℚ m ↔ ClassLift (· = 0) q := by
  rw [wholeSpace_iff,class_full_iff]

theorem whole_rank (R : Type*) [CommRing R] [StrongRankCondition R] (m : ℕ) :
    Module.finrank R (wholeSpace R m) = m^2 + m := by
  rw [wholeSpace,page_rank _ _ (by omega),ite_eq_right (by omega),
    show m + 2 - 2 * (m + 2) = 0 by omega]
  simp

end Nilsson.Affine
