module

public import Nilsson.RecognitionSpaces
public import Nilsson.RecognitionExtension

/-! Generation by actual finite expressions. The only tensor operations
are adjoining a specified tensor, permuting slots and contracting a
block with a specified tensor, besides ordinary linear combinations. -/
@[expose] public section
noncomputable section
namespace Nilsson.Recognition
open Module LinearMap Matrix

variable {I K A B : Type*} [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B]
variable [Fintype I] [DecidableEq I] {m n : ℕ}

variable (D : Family K I) (G : Matrix I I K) (U : Spaces K I)

variable (h : Restricted G U)

theorem normalized (hs : Stable D G U) : Normalized (moments G U h) := by
  intro i j
  have he : (Pi.single j (1:K)) = (1 : Tensor K I 0) := by
    ext k
    rw [Subsingleton.elim k j,Pi.single_eq_same]
    rfl
  rw [moments,LinearMap.toMatrix'_apply,he,proj,project_fixed _ _ _ _ hs.unit]
  rfl

variable (L : Type*) [Field L] [Algebra K L] [IsAlgClosed L] [CharZero K]

include h in
theorem in_stable (hc : Perfect D) (hs : Stable D G U) (v : Tensor K I n)
    (hv : GeometricFix D v L) : v ∈ U n := by
  have he := over_recover D v L _ (symmetric D G U h hs) hc
    (inserts D G U h hs) (normalized D G U h hs) hv
  rw [moments,LinearMap.toMatrix'_mulVec] at he
  rw [← he]
  exact project_mem _ _ _ _

inductive Expression : ∀ {k : ℕ}, Tensor K I k → Prop
  | unit : Expression (1 : Tensor K I 0)
  | zero (k : ℕ) : Expression (0 : Tensor K I k)
  | add {k} {x y : Tensor K I k} : Expression x → Expression y → Expression (x+y)
  | scale {k} (c : K) {x : Tensor K I k} : Expression x → Expression (c • x)
  | shuffle {k} (e : Equiv.Perm (Fin k)) {x : Tensor K I k} :
      Expression x → Expression (perm e x)
  | insert {k l} {x : Tensor K I k} {v : Tensor K I l} :
      Expression x → v ∈ D l → Expression (join x v)
  | contract {k l} {x : Tensor K I (k+l)} {v : Tensor K I l} :
      Expression x → v ∈ D l → Expression (cap G v x)

def generated : Spaces K I := fun _ =>
  { carrier := {x | Expression D G x}
    zero_mem' := Expression.zero _
    add_mem' := fun hx hy => Expression.add hx hy
    smul_mem' := fun c _ hx => Expression.scale c hx }

omit [DecidableEq I] [CharZero K] in
theorem generated_stable : Stable D G (generated D G) where
  unit := Expression.unit
  shuffle _ e _ h := Expression.shuffle e h
  insert _ _ _ hx _ hv := Expression.insert hx hv
  contract _ _ _ hx _ hv := Expression.contract hx hv

theorem recognition (hc : Perfect D) (hr : Restricted G (generated D G))
    (v : Tensor K I n) (hv : GeometricFix D v L) : Expression D G v :=
  in_stable D G _ hr L hc (generated_stable D G) v hv

end Nilsson.Recognition

