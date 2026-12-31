module

public import Nilsson.SwitchHessian

/-!
Derive the switch comparison from the local equation
restriction minus representative, the common coboundaries and the
isotropy of relaxed classes. All changed places are treated together.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian
open Obstruction LinearMap
attribute [local instance] Frame.uGroup Frame.zGroup Frame.uModule Frame.zModule
  Switch.jGroup Switch.jModule

variable {C W : Type} [AddCommGroup C] [Module F C] [AddCommGroup W] [Module F W]

/-- The changed local rows. H is the direct sum of the actual local
one-cochains, and boundary is the common space of coboundaries.
Coordinates α and β on the old and new Kummer classes give the local
pairing in the reciprocity identity. Their extensions away from the
actual cocycles are immaterial. -/
structure Sites (P : Frame C W) (h : ℕ) where
  H : Type
  [hGroup : AddCommGroup H]
  [hModule : Module F H]
  boundary : Submodule F H
  aux : Submodule F P.U
  rest : P.U →ₗ[F] P.Z
  row : P.Z →ₗ[F] H
  put : H →ₗ[F] P.Z
  row_rest : ∀ u, row (rest u) = 0
  row_put : ∀ z, row (put z) = z
  res : P.U →ₗ[F] H
  old : P.U →ₗ[F] H
  new : P.U →ₗ[F] H
  α : H →ₗ[F] (Fin h → F)
  β : H →ₗ[F] (Fin h → F) →ₗ[F] F
  original : ∀ u, P.D u = rest u + put (res u - old u)
  rest_zero : ∀ z ∈ aux, rest z = 0
  res_zero : ∀ z ∈ aux, res z = 0
  old_local : ∀ u, ∃ z ∈ aux, old z = old u
  new_local : ∀ u, ∃ z ∈ aux, new z = new u
  old_faithful : ∀ z ∈ aux, old z = 0 → z = 0
  new_faithful : ∀ z ∈ aux, new z = 0 → z = 0
  old_boundaries : ∀ b ∈ boundary, ∃ z ∈ aux, old z = b
  new_boundaries : ∀ b ∈ boundary, ∃ z ∈ aux, new z = b
  old_class : ∀ u, α (old u) = 0 → old u ∈ boundary
  new_class : ∀ u, β (new u) = 0 → new u ∈ boundary
  old_line : ∀ u, β (old u) = 0
  new_line : ∀ u, α (new u) = 0
  reciprocity : ∀ u v, rest u = 0 → rest v = 0 →
    β (res u) (α (res v)) + β (res v) (α (res u)) = 0
  L_aux : ∀ A z, z ∈ aux → P.L A z = 0
  N_aux : ∀ A B z, z ∈ aux → P.N A B z = 0
  L_row : ∀ A u, row (P.L A u) = 0
  N_row : ∀ A B u, row (P.N A B u) = 0

attribute [local instance] Sites.hGroup Sites.hModule

namespace Sites

variable {P : Frame C W} {h : ℕ} (S : Sites P h)

def differential : P.U →ₗ[F] P.Z := S.rest + S.put.comp (S.res - S.new)

def classes : W →ₗ[F] (Fin h → F) := S.α.comp (S.res.comp P.w)

theorem switched_row (v : P.U) :
    S.row (S.differential v) = S.res v - S.new v := by
  simp only [differential, LinearMap.add_apply, comp_apply, LinearMap.sub_apply,
    map_add, S.row_rest, S.row_put, zero_add]

theorem old_rest (v : P.U) (hv : P.D v = 0) : S.rest v = 0 ∧ S.res v = S.old v := by
  have he := congrArg S.row hv
  rw [S.original, map_add, S.row_rest, S.row_put, zero_add, map_zero, sub_eq_zero] at he
  rw [S.original, he, sub_self, map_zero, add_zero] at hv
  exact ⟨hv,he⟩

theorem new_rest (v : P.U) (hv : S.differential v = 0) :
    S.rest v = 0 ∧ S.res v = S.new v := by
  have he := S.switched_row v
  rw [hv, map_zero, eq_comm, sub_eq_zero] at he
  simp only [differential, LinearMap.add_apply, comp_apply, LinearMap.sub_apply,
    he, sub_self, map_zero, add_zero] at hv
  exact ⟨hv,he⟩

theorem old_trivial (v : P.U) (hv : v ∈ S.aux) (h0 : P.D v = 0) : v = 0 :=
  S.old_faithful v hv ((S.old_rest v h0).2.symm.trans (S.res_zero _ hv))

theorem new_trivial (v : P.U) (hv : v ∈ S.aux) (h0 : S.differential v = 0) : v = 0 :=
  S.new_faithful v hv ((S.new_rest v h0).2.symm.trans (S.res_zero _ hv))

/-- The old and new local coordinates are orthogonal on every pair
of old and new global cocycles, by relaxed isotropy. -/
theorem orthogonal (v : P.U) (hv : S.differential v = 0) (x : W) :
    S.β (S.res v) (S.classes x) = 0 := by
  have hx := S.old_rest _ (P.kernel x)
  have he := S.reciprocity v _ (S.new_rest v hv).1 hx.1
  unfold classes
  rw [comp_apply, comp_apply, hx.2]
  simpa only [hx.2, S.old_line, LinearMap.zero_apply, add_zero] using he

/-- Replace a local representative by one in the other Kummer space,
using the common coboundary when the old class is zero. -/
theorem replace_new (u : P.U) (hu : S.row (P.D u) = 0) (h0 : S.α (S.res u) = 0) :
    ∃ z ∈ S.aux, S.differential (u+z) = P.D u := by
  rw [S.original, map_add, S.row_rest, S.row_put, zero_add, sub_eq_zero] at hu
  rw [hu] at h0
  obtain ⟨z,hz,he⟩ := S.new_boundaries _ (S.old_class u h0)
  obtain ⟨w,hw,hw'⟩ := S.new_local u
  have ha := S.aux.sub_mem hz hw
  refine ⟨z-w,ha,?_⟩
  have hn : S.new (u + (z-w)) = S.old u := by
    rw [map_add, map_sub, hw', he, add_sub_cancel]
  rw [S.original]
  change S.rest _ + S.put (S.res _ - S.new _) = _
  rw [hn, map_add, S.rest_zero _ ha, add_zero, map_add, S.res_zero _ ha, add_zero]

theorem replace_old (v : P.U) (hv : S.differential v = 0) (h0 : S.β (S.res v) = 0) :
    ∃ z ∈ S.aux, P.D (v+z) = 0 := by
  obtain ⟨hr,he⟩ := S.new_rest v hv
  rw [he] at h0
  obtain ⟨z,hz,hz'⟩ := S.old_boundaries _ (S.new_class v h0)
  obtain ⟨w,hw,hw'⟩ := S.old_local v
  have ha := S.aux.sub_mem hz hw
  refine ⟨z-w,ha,?_⟩
  have hn : S.old (v + (z-w)) = S.new v := by
    rw [map_add, map_sub, hw', hz', add_sub_cancel]
  rw [S.original, hn, map_add, hr, S.rest_zero _ ha, zero_add, map_add, S.res_zero _ ha,
    add_zero, he, sub_self, map_zero, add_zero]

/-- The only condition on the supply of old classes is surjectivity
of the joint evaluation map at the selected primes. -/
def comparison (hs : Function.Surjective S.classes) : Switch P where
  J := Fin h → F
  D := S.differential
  unchanged := ker S.row
  aux := S.aux
  loc := S.α.comp S.res
  dualLoc := S.β.comp S.res
  onto := hs
  isotropic := S.orthogonal
  new_zero v hv := by
    rw [comp_apply, (S.new_rest v hv).2, S.new_line]
  toNew := S.replace_new
  toOld := S.replace_old
  local_zero z hz := by rw [comp_apply, S.res_zero z hz, map_zero]
  L_zero := S.L_aux
  N_zero := S.N_aux
  L_rows := S.L_row
  N_rows := S.N_row

/-- If two representatives can differ only at the auxiliary coordinates,
their old classes coincide. -/
theorem unique_old (hw : Function.Injective P.w) (v : P.U) (x y : W)
    (hx : v - P.w x ∈ S.aux) (hy : v - P.w y ∈ S.aux) : x = y := by
  apply hw
  apply sub_eq_zero.mp
  apply S.old_trivial
  · have e := S.aux.sub_mem hy hx
    rwa [sub_sub_sub_cancel_left] at e
  · rw [map_sub, P.kernel, P.kernel, sub_self]

/-- Every new representative differs from a retained old representative
by auxiliary coordinates only, and conversely. -/
theorem correspond (hs : Function.Surjective S.classes) :
    (∀ v : ker S.differential, ∃ x : ker S.classes, v.val - P.w x.val ∈ S.aux) ∧
    (∀ x : ker S.classes, ∃ v : ker S.differential, v.val - P.w x.val ∈ S.aux) := by
  let T := S.comparison hs
  constructor
  · intro v
    obtain ⟨x,z,hz,he⟩ := T.kernel_old v.val v.property
    have hc : S.classes x = 0 := by
      apply (T.retained x).mp
      refine ⟨-z, T.aux.neg_mem hz, ?_⟩
      rw [← he, add_neg_cancel_right]
      exact v.property
    refine ⟨⟨x,hc⟩, ?_⟩
    change v.val - P.w x ∈ S.aux
    rw [← he, sub_add_cancel_left]
    exact T.aux.neg_mem hz
  · intro x
    obtain ⟨z,hz,he⟩ := (T.retained x.val).mpr x.property
    refine ⟨⟨_,he⟩, ?_⟩
    change P.w x.val + z - P.w x.val ∈ S.aux
    rw [add_sub_cancel_left]
    exact hz

/-- The switched kernel is linearly isomorphic to exactly the old
localization kernel. The equivalence preserves the common coordinates. -/
theorem kernel_equiv (hs : Function.Surjective S.classes) (hw : Function.Injective P.w) :
    ∃ e : ker S.differential ≃ₗ[F] ker S.classes,
      ∀ v, v.val - P.w (e v).val ∈ S.aux := by
  obtain ⟨before,after⟩ := S.correspond hs
  choose f hf using before
  let g : ker S.differential →ₗ[F] ker S.classes :=
    { toFun := f
      map_add' := by
        intro u v
        apply Subtype.ext
        apply S.unique_old hw _ _ _ (hf (u+v))
        change u.val + v.val - P.w ((f u).val + (f v).val) ∈ S.aux
        rw [map_add, add_sub_add_comm]
        exact S.aux.add_mem (hf u) (hf v)
      map_smul' := by
        intro c u
        apply Subtype.ext
        apply S.unique_old hw _ _ _ (hf (c • u))
        change c • u.val - P.w (c • (f u).val) ∈ S.aux
        rw [map_smul, ← smul_sub]
        exact S.aux.smul_mem _ (hf u) }
  have inj : Function.Injective g := by
    intro u v he
    change f u = f v at he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply S.new_trivial
    · have h := S.aux.sub_mem (hf u) (hf v)
      rwa [he, sub_sub_sub_cancel_right] at h
    · rw [map_sub, mem_ker.mp u.property, mem_ker.mp v.property, sub_self]
  have sur : Function.Surjective g := by
    intro x
    obtain ⟨v,hv⟩ := after x
    exact ⟨v,Subtype.ext (S.unique_old hw _ _ _ (hf v) hv)⟩
  exact ⟨LinearEquiv.ofBijective g ⟨inj,sur⟩,hf⟩

end Sites
end Nilsson.Hessian
