module

public import Nilsson.WaveAbstract

/-! Injectivity on wave primitives implies hard Lefschetz on every
bidegree. This is the second half of the induction in bridge.tex,
Section "Completion of the proof of Theorem th:hl". -/
@[expose] public section
noncomputable section
namespace Nilsson.Wave
open Module LinearMap
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A second grading and class L for which the reflected isomorphisms
have yet to be proved. The first operator already satisfies hard Lefschetz. -/
structure Panel (X : Axis V) (ψ : Pairing V) where
  G : ℤ → Submodule ℝ V
  L : End ℝ V
  bounded : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → G n = ⊥
  lower : ∀ k x, x ∈ G k → L x ∈ G (k-2)
  across : ∀ a x, x ∈ X.G a → L x ∈ X.G a
  commute : Commute X.E L
  stable : ∀ b, X.Stable (G b)
  rows : ∀ b, ⨆ a, X.G a ⊓ G b = G b
  cols : ∀ a, ⨆ b, G b ⊓ X.G a = X.G a
  skew : ∀ x y, ψ (L x) y = -ψ x (L y)
  orth : ∀ a b, a+b ≠ 0 → ∀ x ∈ G a, ∀ y ∈ G b, ψ x y = 0

variable {X : Axis V} {ψ : Pairing V}

/-- Duality on a specified pair of subspaces. -/
def TestsAll (ψ : Pairing V) (S T : Submodule ℝ V) : Prop :=
  ∀ x ∈ S, (∀ y ∈ T, ψ x y = 0) → x = 0

theorem TestsAll.dim [FiniteDimensional ℝ V] {S T : Submodule ℝ V}
    (h : TestsAll ψ S T) : finrank ℝ S ≤ finrank ℝ T := by
  let f : S →ₗ[ℝ] Dual ℝ T := (ψ ∘ₗ S.subtype).compl₂ T.subtype
  have inj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply h _ (S.sub_mem x.2 y.2)
    intro z hz
    rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
    exact DFunLike.congr_fun he (⟨z,hz⟩ : T)
  exact (LinearMap.finrank_le_finrank_of_injective inj).trans_eq Subspace.dual_finrank_eq

/-- A finite-dimensional bijection criterion stated on ambient subspaces. -/
theorem reflect_of_inj [FiniteDimensional ℝ V] (f : End ℝ V) (S T : Submodule ℝ V)
    (maps : ∀ x ∈ S, f x ∈ T) (inj : ∀ x ∈ S, f x = 0 → x = 0)
    (dim : finrank ℝ T ≤ finrank ℝ S) : Set.BijOn (⇑f) (S : Set V) (T : Set V) := by
  have hinj : Set.InjOn (⇑f) (S : Set V) := by
    intro x hx y hy he
    exact sub_eq_zero.mp (inj _ (S.sub_mem hx hy) (by rw [map_sub,he,sub_self]))
  let g : S →ₗ[ℝ] T := (f ∘ₗ S.subtype).codRestrict T (fun x => maps x x.2)
  have hg : Function.Injective g := fun x y h =>
    Subtype.ext (hinj x.2 y.2 (congrArg Subtype.val h))
  have eq := le_antisymm (LinearMap.finrank_le_finrank_of_injective hg) dim
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp hg
  refine ⟨fun _ => maps _,hinj,?_⟩
  intro y hy
  obtain ⟨x,hx⟩ := sur ⟨y,hy⟩
  exact ⟨x,x.2,congrArg Subtype.val hx⟩

namespace Panel
variable (P : Panel X ψ)

def cell (a b : ℤ) := X.G a ⊓ P.G b

theorem total : ⨆ k, P.G k = ⊤ := by
  apply top_unique
  rw [← X.total]
  refine iSup_le fun a => ?_
  rw [← P.cols a]
  exact iSup_le fun b => le_iSup_of_le b inf_le_left

theorem across_pow (i : ℕ) {a : ℤ} {x : V} (hx : x ∈ X.G a) :
    (P.L^i) x ∈ X.G a := by
  induction i with
  | zero => simpa
  | succ i ih => rw [step_pow]; exact P.across _ _ ih

theorem lower_pow (i : ℕ) {k : ℤ} {x : V} (hx : x ∈ P.G k) :
    (P.L^i) x ∈ P.G (k - 2*i) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [step_pow,show k - 2*↑(i+1:ℕ) = k - 2*i - 2 by omega]
    exact P.lower _ _ ih

theorem maps (n : ℕ) {x : V} (hx : x ∈ P.G n) : (P.L^n) x ∈ P.G (-(n:ℤ)) := by
  simpa only [show (n:ℤ)-2*n = -(n:ℤ) by omega] using P.lower_pow n hx

theorem stable_kernel (n : ℕ) : X.Stable (P.G n ⊓ ker (P.L^n)) where
  down x hx := by
    refine ⟨(P.stable _).down _ hx.1,mem_ker.mpr ?_⟩
    rw [← inter _ _ P.commute,mem_ker.mp hx.2,map_zero]
  up m x hx hk := by
    obtain ⟨z,hz,hk',e⟩ := (P.stable _).up m _ hx.1 hk
    refine ⟨z,⟨hz,mem_ker.mpr ?_⟩,hk',e⟩
    apply (X.hard m).injOn (P.across_pow n hk') (zero_mem _)
    rw [← mul_apply_eq_comp,((P.commute.pow_left m).pow_right n).eq,mul_apply_eq_comp,
      e,mem_ker.mp hx.2,map_zero]

def PrimInjective : Prop :=
  ∀ m n : ℕ, ∀ x ∈ X.prim m, x ∈ P.G n → (P.L^n) x = 0 → x = 0

theorem cell_inj (hp : P.PrimInjective) (a : ℤ) (n : ℕ)
    (x : V) (hx : x ∈ P.cell a n) (h0 : (P.L^n) x = 0) : x = 0 := by
  refine (P.stable_kernel n).strings (fun _ y => y = 0) (fun _ => rfl)
    (fun _ _ _ h g => by rw [h,g,add_zero]) ?_ ⟨hx.2,mem_ker.mpr h0⟩ hx.1
  intro m i _ u hu hv
  rw [hp m n u hv hu.1 (mem_ker.mp hu.2),map_zero]

theorem dual (hx : Compatible X ψ) (hs : Separates ψ) (a b : ℤ) :
    TestsAll ψ (P.cell a b) (P.cell (-a) (-b)) := by
  intro x hxy hz
  apply hs
  intro v
  refine X.grade_induction (P := fun y => ψ x y = 0) v (map_zero _)
    (fun u v hu hv => by rw [map_add,hu,hv,add_zero]) ?_
  intro k y hy
  by_cases hk : k = -a
  · subst k
    rw [← P.cols] at hy
    refine Submodule.iSup_induction (motive := fun v => ψ x v = 0) _ hy ?_ (map_zero _)
      (fun u v hu hv => by rw [map_add,hu,hv,add_zero])
    intro j z hj
    by_cases e : j = -b
    · subst j
      exact hz z ⟨hj.2,hj.1⟩
    exact P.orth b j (by omega) _ hxy.2 _ hj.1
  exact hx.orth a k (by omega) _ hxy.1 y hy

theorem wave_dim_nat (m : ℕ) (b : ℤ) :
    finrank ℝ (P.cell (-(m:ℤ)) b) = finrank ℝ (P.cell m b) := by
  let f : P.cell m b →ₗ[ℝ] P.cell (-(m:ℤ)) b :=
    ((X.E^m) ∘ₗ (P.cell m b).subtype).codRestrict _
      (fun v => ⟨(X.hard m).mapsTo v.2.1,(P.stable _).down_pow v.2.2 _⟩)
  have bij : Function.Bijective f := by
    constructor
    · exact fun u v h => Subtype.ext ((X.hard m).injOn u.2.1 v.2.1 (congrArg Subtype.val h))
    intro x
    obtain ⟨z,hz,hk,e⟩ := (P.stable b).up m _ x.2.2 x.2.1
    exact ⟨⟨z,hk,hz⟩,Subtype.ext e⟩
  exact (LinearEquiv.ofBijective f bij).finrank_eq.symm

theorem wave_dim (a b : ℤ) : finrank ℝ (P.cell (-a) b) = finrank ℝ (P.cell a b) := by
  by_cases ha : 0 ≤ a
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, a = n := ⟨a.toNat,by omega⟩
    exact P.wave_dim_nat _ _
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, a = -↑n := ⟨(-a).toNat,by omega⟩
  rw [neg_neg,P.wave_dim_nat]

variable [FiniteDimensional ℝ V]

theorem cell_bij (hx : Compatible X ψ) (hs : Separates ψ) (hp : P.PrimInjective)
    (a : ℤ) (n : ℕ) :
    Set.BijOn (⇑(P.L^n)) (P.cell a n : Set V) (P.cell a (-(n:ℤ)) : Set V) := by
  apply reflect_of_inj (P.L^n) (P.cell a n) (P.cell a (-(n:ℤ))) (fun x h => ⟨P.across_pow n h.1,P.maps n h.2⟩) (P.cell_inj hp a n)
  have h := (P.dual hx hs a (-(n:ℤ))).dim
  rwa [neg_neg,P.wave_dim] at h

theorem hard (hx : Compatible X ψ) (hs : Separates ψ) (hp : P.PrimInjective) (n : ℕ) :
    Set.BijOn (⇑(P.L^n)) (P.G n : Set V) (P.G (-(n:ℤ)) : Set V) := by
  have dualG : ∀ b : ℤ, TestsAll ψ (P.G b) (P.G (-b)) := by
    intro b x hx' hz
    apply hs
    intro y
    have mem : y ∈ ⨆ b, P.G b := by rw [P.total]; exact trivial
    refine Submodule.iSup_induction (motive := fun v => ψ x v = 0) _ mem ?_ (map_zero _)
      (fun u v hu hv => by rw [map_add,hu,hv,add_zero])
    intro j z hj
    by_cases e : j = -b
    · subst j; exact hz _ hj
    exact P.orth b j (by omega) _ hx' _ hj
  let f : P.G n →ₗ[ℝ] P.G (-(n:ℤ)) :=
    ((P.L^n) ∘ₗ (P.G n).subtype).codRestrict _ (fun x => P.maps _ x.2)
  have onto : P.G (-(n:ℤ)) ≤ (P.G n).map (P.L^n) := by
    rw [← P.rows (-(n:ℤ))]
    apply iSup_le
    intro a y hy
    obtain ⟨z,hz,e⟩ := (P.cell_bij hx hs hp a n).surjOn hy
    exact ⟨z,hz.2,e⟩
  apply reflect_of_inj _ _ _ (fun _ => P.maps n)
  · have sur : Function.Surjective f := by
      intro y
      obtain ⟨x,hx',e⟩ := onto y.2
      exact ⟨⟨x,hx'⟩,Subtype.ext e⟩
    have dim := (dualG (-(n:ℤ))).dim
    rw [neg_neg] at dim
    have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm (dualG n).dim dim)).mpr sur
    intro x hx' he
    exact congrArg Subtype.val (inj (show f ⟨x,hx'⟩ = f 0 by rw [map_zero]; exact Subtype.ext he))
  · have dim := (dualG (-(n:ℤ))).dim
    rwa [neg_neg] at dim

def axis (hx : Compatible X ψ) (hs : Separates ψ) (hp : P.PrimInjective) : Axis V where
  G := P.G
  E := P.L
  total := P.total
  bounded := P.bounded
  lower := P.lower
  hard := P.hard hx hs hp

theorem complete (hx : Compatible X ψ) (hs : Separates ψ) (hp : P.PrimInjective) :
    ∃ Y : Axis V, Y.G = P.G ∧ Y.E = P.L ∧ Compatible Y ψ ∧ Along X Y ∧ Along Y X := by
  refine ⟨P.axis hx hs hp,rfl,rfl,⟨P.skew,P.orth⟩,⟨P.commute,P.stable,P.rows⟩,
    P.commute.symm,?_,P.cols⟩
  intro a
  refine ⟨P.across a,?_⟩
  intro n x ha hb
  obtain ⟨z,hz,e⟩ := (P.cell_bij hx hs hp a n).surjOn (show x ∈ P.cell a (-(n:ℤ)) from ⟨ha,hb⟩)
  exact ⟨z,hz.1,hz.2,e⟩

end Panel
end Nilsson.Wave
