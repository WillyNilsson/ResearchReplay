module

public import Nilsson.CochainSquare
public import Nilsson.Control

/-!
Preserving the mixed obstruction while cutting the ordinary space (§7.1).
The ordered test vector need not belong to the radical of the new pairing.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian
open Obstruction

/-- A linear solution operator, chosen once on the full residual target.
Only its restriction to the image of the differential is prescribed. -/
theorem inverse_on_range {U Z : Type*} [AddCommGroup U] [AddCommGroup Z]
    [Module F U] [Module F Z] (D : U →ₗ[F] Z) :
    ∃ S : Z →ₗ[F] U, ∀ z ∈ LinearMap.range D, D (S z) = z := by
  obtain ⟨T,ht⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  obtain ⟨S,hs⟩ := T.exists_extend
  refine ⟨S, fun z hz => ?_⟩
  let z' : LinearMap.range D := ⟨z,hz⟩
  have he : S z = T z' := DFunLike.congr_fun hs z'
  rw [he]
  exact congrArg Subtype.val (DFunLike.congr_fun ht z')

/-- Mod-two data before any of the first switches.
C is the entire joint parameter space and W the space of one twist.
L and N are the linear and mixed coefficients of the cochain operator.
The solvability condition expresses lifting to four on the radical. -/
structure Frame (C W : Type*) [AddCommGroup C] [Module F C]
    [AddCommGroup W] [Module F W] where
  U : Type
  Z : Type
  [uGroup : AddCommGroup U]
  [zGroup : AddCommGroup Z]
  [uModule : Module F U]
  [zModule : Module F Z]
  D : U →ₗ[F] Z
  w : W →ₗ[F] U
  test : W →ₗ[F] Z →ₗ[F] F
  L : C →ₗ[F] U →ₗ[F] Z
  N : C →ₗ[F] C →ₗ[F] U →ₗ[F] Z
  symm : ∀ A B, N A B = N B A
  diag : ∀ A, N A A = L A
  kernel : ∀ x, D (w x) = 0
  exact : ∀ u, D u = 0 → ∃ x, w x = u
  liftable : ∀ A x, (∀ y, test y (L A (w x)) = 0) →
    L A (w x) ∈ LinearMap.range D

attribute [local instance] Frame.uGroup Frame.zGroup Frame.uModule Frame.zModule

variable {C W : Type*} [AddCommGroup C] [Module F C] [AddCommGroup W] [Module F W]

namespace Frame
variable (P : Frame C W)

def S := (inverse_on_range P.D).choose

theorem solve (A : C) (x : W) (h : ∀ y, P.test y (P.L A (P.w x)) = 0) :
    P.D (P.S (P.L A (P.w x))) = P.L A (P.w x) :=
  (inverse_on_range P.D).choose_spec _ (P.liftable A x h)

/-- The formula from `eq:obshess` extended to all directions, before
the selected subspace and its annihilator have been chosen. -/
def response (A B : C) : Form F W :=
  LinearMap.mk₂ F (fun y x => P.test y
    (P.N A B (P.w x) + (P.L A (P.S (P.L B (P.w x))) + P.L B (P.S (P.L A (P.w x))))))
    (by intros; simp only [map_add, LinearMap.add_apply]; abel)
    (by intros; simp only [map_smul, LinearMap.smul_apply])
    (by intros; simp only [map_add]; abel)
    (by intros; simp only [map_smul, smul_add, map_add])

theorem response_apply (A B : C) (y x : W) :
    P.response A B y x = P.test y (P.N A B (P.w x) +
      (P.L A (P.S (P.L B (P.w x))) + P.L B (P.S (P.L A (P.w x))))) := rfl

def b : C →ₗ[F] C →ₗ[F] Form F W :=
  LinearMap.mk₂ F P.response
    (by intros; ext; simp only [response_apply, map_add, LinearMap.add_apply]; abel)
    (by intros; ext; simp only [response_apply, map_smul, LinearMap.smul_apply, smul_add, map_add])
    (by intros; ext; simp only [response_apply, map_add, LinearMap.add_apply]; abel)
    (by intros; ext; simp only [response_apply, map_smul, LinearMap.smul_apply, smul_add, map_add])

theorem b_apply (A B : C) (y x : W) :
    P.b A B y x = P.test y (P.N A B (P.w x) +
      (P.L A (P.S (P.L B (P.w x))) + P.L B (P.S (P.L A (P.w x))))) := rfl

theorem b_symm (A B : C) : P.b A B = P.b B A := by
  ext y x
  rw [b_apply, b_apply, P.symm, add_comm (P.L A _)]

theorem b_diag (A : C) (y x : W) : P.b A A y x = P.test y (P.L A (P.w x)) := by
  rw [b_apply, P.diag, map_add, map_add, twice, add_zero]

end Frame

/-- Simultaneous changes of local equations. The unchanged target
subspace has zero components at the switched primes. The subspace
`aux` consists of changes to the corresponding auxiliary coordinates.

The old local classes are recorded by `loc` and the complementary
coordinates by `dualLoc`. Reciprocity tests a new cocycle against every
old class. The two conversion rules only concern local representatives
with zero local classes. -/
structure Switch (P : Frame C W) where
  J : Type
  [jGroup : AddCommGroup J]
  [jModule : Module F J]
  D : P.U →ₗ[F] P.Z
  unchanged : Submodule F P.Z
  aux : Submodule F P.U
  loc : P.U →ₗ[F] J
  dualLoc : P.U →ₗ[F] J →ₗ[F] F
  onto : ∀ t, ∃ x, loc (P.w x) = t
  isotropic : ∀ v, D v = 0 → ∀ x, dualLoc v (loc (P.w x)) = 0
  new_zero : ∀ v, D v = 0 → loc v = 0
  toNew : ∀ u, P.D u ∈ unchanged → loc u = 0 → ∃ z ∈ aux, D (u + z) = P.D u
  toOld : ∀ v, D v = 0 → dualLoc v = 0 → ∃ z ∈ aux, P.D (v + z) = 0
  local_zero : ∀ z ∈ aux, loc z = 0
  L_zero : ∀ A z, z ∈ aux → P.L A z = 0
  N_zero : ∀ A B z, z ∈ aux → P.N A B z = 0
  L_rows : ∀ A u, P.L A u ∈ unchanged
  N_rows : ∀ A B u, P.N A B u ∈ unchanged

attribute [local instance] Switch.jGroup Switch.jModule

namespace Switch

variable {P : Frame C W} (T : Switch P)

/-- Any new kernel vector differs from an old one only in switched
auxiliary coordinates. Reciprocity eliminates all new coordinates
at once by the surjectivity of the combined old localizations. -/
theorem kernel_old (v : P.U) (h : T.D v = 0) :
    ∃ x, ∃ z ∈ T.aux, v + z = P.w x := by
  have hd : T.dualLoc v = 0 := by
    ext t
    obtain ⟨x, rfl⟩ := T.onto t
    exact T.isotropic v h x
  obtain ⟨z,hz,h0⟩ := T.toOld v h hd
  obtain ⟨x,hx⟩ := P.exact _ h0
  exact ⟨x,z,hz,hx.symm⟩

/-- Exactly the intersection of the old localization kernels survives. -/
theorem retained (x : W) :
    (∃ z ∈ T.aux, T.D (P.w x + z) = 0) ↔ T.loc (P.w x) = 0 := by
  constructor
  · rintro ⟨z,hz,h⟩
    simpa only [map_add, T.local_zero z hz, add_zero] using T.new_zero _ h
  · intro h
    obtain ⟨z,hz,h0⟩ := T.toNew _ (by rw [P.kernel]; exact T.unchanged.zero_mem) h
    exact ⟨z,hz,h0.trans (P.kernel _)⟩

/-- The output of L after testing on a killed row ignores the choice
of solution to the switched equation. -/
theorem lift_independent (A : C) (y : W)
    (hy : ∀ w, P.test y (P.L A (P.w w)) = 0) (u v : P.U) (he : T.D u = T.D v) :
    P.test y (P.L A u) = P.test y (P.L A v) := by
  obtain ⟨x,z,hz,h⟩ := T.kernel_old (u-v) (by rw [map_sub, he, sub_self])
  have e := hy x
  rwa [← h, map_add, T.L_zero A z hz, add_zero, map_sub, map_sub, sub_eq_zero] at e

/-- Correct one old solution at all switched primes simultaneously.
The mixed test of every new solution equals that of the fixed old
solution. The correcting kernel vector may depend on the input. -/
theorem compare (A B : C) (y x : W)
    (hy : ∀ w, P.test y (P.L A (P.w w)) = 0)
    (hx : ∀ w, P.test w (P.L B (P.w x)) = 0)
    (v : P.U) (hv : T.D v = P.L B (P.w x)) :
    P.test y (P.L A v) = P.test y (P.L A (P.S (P.L B (P.w x)))) := by
  let u := P.S (P.L B (P.w x))
  have hu : P.D u = P.L B (P.w x) := P.solve B x hx
  obtain ⟨w,hw⟩ := T.onto (T.loc u)
  have he : P.D (u - P.w w) = P.L B (P.w x) := by
    rw [map_sub, P.kernel, sub_zero, hu]
  obtain ⟨z,hz,hd⟩ := T.toNew (u - P.w w) (by rw [he]; exact T.L_rows _ _)
    (by rw [map_sub, hw, sub_self])
  rw [T.lift_independent A y hy v _ (hv.trans (hd.trans he).symm),
    map_add, T.L_zero A z hz, add_zero, map_sub, map_sub, hy, sub_zero]

/-- Equality of the old and new Hessians, for an arbitrary starting
parameter at which the input column lifts. Only the reductions of
the linear and mixed operator coefficients have to coincide. -/
theorem hessian {q : ℕ} {E : Type*} [AddCommGroup E] (A B : C) (y x : W)
    (hAy : ∀ w, P.test y (P.L A (P.w w)) = 0)
    (hBy : ∀ w, P.test y (P.L B (P.w w)) = 0)
    (hAx : ∀ w, P.test w (P.L A (P.w x)) = 0)
    (hBx : ∀ w, P.test w (P.L B (P.w x)) = 0)
    (test : P.Z →ₗ[F] F) (kill : ∀ u, test (T.D u) = 0)
    (same : ∀ z ∈ T.unchanged, test z = P.test y z) {m : E → ℕ}
    (col : Column q E P.U P.Z T.D test m)
    (base : col.modX (col.lift 0) - P.w x ∈ T.aux)
    (g h : E) (face : col.Face g h (P.L A) (P.L B) (P.N A B)) :
    (↑(m (g+h) / 2) : F) - ↑(m g / 2) - (↑(m h / 2) - ↑(m 0 / 2)) =
      P.b A B y x := by
  obtain ⟨a,b,ha,hb,hc⟩ := col.obstruction g h _ _ _ face kill
  have fixed (Q : C) : P.L Q (col.modX (col.lift 0)) = P.L Q (P.w x) := by
    rw [← sub_eq_zero, ← map_sub]
    exact T.L_zero Q _ base
  have mixed : P.N A B (col.modX (col.lift 0)) = P.N A B (P.w x) := by
    rw [← sub_eq_zero, ← map_sub]
    exact T.N_zero A B _ base
  rw [fixed] at ha hb
  rw [hc, mixed, same _ (T.unchanged.add_mem (T.unchanged.add_mem
    (T.N_rows _ _ _) (T.L_rows _ _)) (T.L_rows _ _)), P.b_apply, add_assoc,
    map_add, map_add, T.compare A B y x hAy hBx b hb, T.compare B A y x hBy hAx a ha,
    map_add, map_add]

end Switch

end Nilsson.Hessian
