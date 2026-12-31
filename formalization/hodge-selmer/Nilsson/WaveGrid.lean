module

public import Nilsson.WaveConjugate

/-! Intersecting the two finite gradings. The stability requirement
on a row says that the reflected isomorphism holds in that row. -/
@[expose] public section
noncomputable section
namespace Nilsson.Wave
open Module LinearMap
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

structure Along (X Y : Axis V) : Prop where
  commute : Commute X.E Y.E
  stable : ∀ b, X.Stable (Y.G b)
  split : ∀ b, ⨆ a, X.G a ⊓ Y.G b = Y.G b

variable {X Y : Axis V}

lemma Rotation.natural (R : Rotation X) (T : End ℝ V) (hc : Commute T X.E)
    (ht : ∀ k x, x ∈ X.G k → T x ∈ X.G k) (v : V) :
    T (R.w v) = R.w (T v) := by
  refine X.strings (fun v => T (R.w v) = R.w (T v)) (by simp)
    (fun x y hx hy => by rw [map_add,map_add,hx,hy,map_add T,map_add]) ?_ v
  intro m i hi x hx
  have hh : T x ∈ X.prim m := by
    refine ⟨ht _ _ hx.1, ?_⟩
    change (X.E^(m+1)) (T x) = 0
    rw [← inter _ _ hc, mem_ker.mp hx.2,map_zero]
  rw [R.rule m i hi x hx, map_smul, inter _ _ hc, inter _ _ hc, R.rule m i hi _ hh]

namespace Along
variable (h : Along X Y)
include h

theorem prim_stable (g : Along Y X) (n : ℕ) : X.Stable (Y.prim n) where
  down x hx := by
    refine ⟨(h.stable _).down x hx.1, ?_⟩
    change (Y.E^(n+1)) (X.E x) = 0
    rw [← inter _ _ h.commute,mem_ker.mp hx.2,map_zero]
  up m x hx hk := by
    obtain ⟨z,hz,hk',hzx⟩ := (h.stable n).up m x hx.1 hk
    refine ⟨z,⟨hz,?_⟩,hk',hzx⟩
    apply (X.hard m).injOn ((g.stable _).down_pow hk' (n+1)) (X.G m).zero_mem
    have hc := (h.commute.pow_left m).pow_right (n+1)
    rw [← mul_apply_eq_comp,hc.eq,mul_apply_eq_comp,hzx,mem_ker.mp hx.2,map_zero]

theorem across (R : Rotation X) (b : ℤ) (x : V) (hx : x ∈ Y.G b) :
    R.w x ∈ Y.G b := by
  rw [← h.split] at hx
  refine Submodule.iSup_induction (motive := fun v => R.w v ∈ Y.G b) _ hx ?_
    (by simp) (fun u v hu hv => by rw [map_add]; exact add_mem hu hv)
  intro k y hy
  refine (h.stable b).strings (fun _ z => R.w z ∈ Y.G b) (by simp)
    (fun _ u v hu hv => by rw [map_add]; exact add_mem hu hv) ?_ hy.2 hy.1
  intro m i hi u hu hp
  rw [R.rule m i hi u hp]
  exact Submodule.smul_mem _ _ ((h.stable b).down_pow hu _)

theorem across_inv (R : Rotation X) (b : ℤ) (x : V) (hx : x ∈ Y.G b) :
    R.w.symm x ∈ Y.G b := by
  rw [← h.split] at hx
  refine Submodule.iSup_induction (motive := fun v => R.w.symm v ∈ Y.G b) _ hx ?_
    (by simp) (fun u v hu hv => by rw [map_add]; exact add_mem hu hv)
  intro k y hy
  refine (h.stable b).strings (fun _ z => R.w.symm z ∈ Y.G b) (by simp)
    (fun _ u v hu hv => by rw [map_add]; exact add_mem hu hv) ?_ hy.2 hy.1
  intro m i hi u hu hp
  have eq := congrArg R.w.symm (R.rule m (m-i) (by omega) u hp)
  rw [R.w.symm_apply_apply, Nat.sub_sub_self hi, map_smul] at eq
  apply (Submodule.smul_mem_iff _ (coeff_ne m (m-i))).mp
  rw [← eq]
  exact (h.stable b).down_pow hu _

theorem rot_op (S : Rotation Y) (x : V) : X.E (S.w x) = S.w (X.E x) :=
  S.natural X.E h.commute (fun b => (h.stable b).down) x

theorem rot_pow (S : Rotation Y) (i : ℕ) (x : V) :
    (X.E^i) (S.w x) = S.w ((X.E^i) x) := by
  induction i with
  | zero => simp
  | succ i ih => rw [step_pow,step_pow,ih,h.rot_op]

theorem rot_rot (g : Along Y X) (R : Rotation X) (S : Rotation Y) (x : V) :
    R.w (S.w x) = S.w (R.w x) :=
  S.natural R.w.toLinearMap (LinearMap.ext fun v => (g.rot_op R v).symm) (h.across R) x

theorem strings (g : Along Y X) (P : V → Prop) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (base : ∀ (m i n j : ℕ), i ≤ m → j ≤ n → ∀ u ∈ X.prim m, u ∈ Y.prim n →
      P ((X.E^i) ((Y.E^j) u))) (x : V) : P x := by
  refine X.grade_induction x zero add ?_
  intro a v hv
  rw [← g.split] at hv
  refine Submodule.iSup_induction (motive := P) _ hv ?_ zero add
  intro b y hy
  refine (h.stable b).strings (fun _ => P) (fun _ => zero)
    (fun _ => add) ?_ hy.1 hy.2
  intro m i hi z hz hzp
  exact (g.prim_stable h m).strings (fun _ u => P ((X.E^i) u))
    (by simpa using zero) (fun _ v w hv hw => by rw [map_add]; exact add _ _ hv hw)
    (fun n j hj u hu hp => base m i n j hi hj u hu hp) hzp hz

end Along
end Nilsson.Wave
