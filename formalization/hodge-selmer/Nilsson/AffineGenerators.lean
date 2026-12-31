module

public import Nilsson.AffineBasisTests

/-!
Explicit normal form up to short edge boundaries. The free group
of integral tangent-valued vertices is generated modulo these boundaries
by constants and differences on independent rows and parameters.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Affine.Edge

variable {I S B C J : Type*} [DecidableEq I] [AddCommGroup S] [AddCommGroup B] [AddCommGroup C]

def post (L : B →ₗ[ℤ] C) (f : Family I S B) : Family I S C := fun i p => L (f i p)

theorem Relations.postcompose {f : Family I S B} (h : Relations f) (L : B →ₗ[ℤ] C) :
    Relations (post L f) := by
  constructor
  · intro i p a
    exact congrArg L (h.axial i p a)
  intro i j hij p a
  simpa only [post,map_add] using congrArg L (h.pair i j hij p a)

theorem post_iter (L : B →ₗ[ℤ] C) (f : Family I S B) (i : I) (l : List (I × S))
    (p : I → S) : iter l (post L f i) p = L (iter l (f i) p) := by
  induction l generalizing p with
  | nil => rfl
  | cons x l ih =>
    rcases x with ⟨j,a⟩
    rw [iter,iter,diff,diff,ih,ih,map_sub]

variable [Module ℚ S]

abbrev Labels (I : Type*) (τ : J → S) := {p : I × List (I × S) // admissible τ p.1 p.2}

def value (τ : J → S) (f : Family I S B) (z : Labels I τ) : B :=
  iter z.val.2 (f z.val.1) 0

def generated (τ : J → S) (f : Family I S B) :=
  Submodule.span ℤ (Set.range (value τ f))

variable [Fintype I] [Module.Finite ℚ S] {τ : J → S}

theorem Relations.generated_mem {f : Family I S B} (h : Relations f)
    (hτ : Submodule.span ℚ (Set.range τ) = ⊤) (i : I) (p : I → S) :
    f i p ∈ generated τ f := by
  have hz : Relations (0 : Family I S (B ⧸ generated τ f)) :=
    ⟨fun _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  let L := (generated τ f).mkQ
  have he : post L f = 0 := by
    apply (h.postcompose L).basis_unique hz _ hτ
    intro j l hl
    rw [post_iter,Pi.zero_apply,iter_zero,Pi.zero_apply]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact Submodule.subset_span ⟨⟨(j,l),hl⟩,rfl⟩
  exact (Submodule.Quotient.mk_eq_zero _).mp (congrFun (congrFun he i) p)

def basicSpan (I : Type*) [DecidableEq I] (τ : J → S) :=
  shortRelations (basisVertex I S) ⊔ generated τ (basisVertex I S)

theorem vertex_span (hτ : Submodule.span ℚ (Set.range τ) = ⊤) (i : I) (p : I → S) :
    basisVertex I S i p ∈ basicSpan I τ := by
  let M := basicSpan I τ
  let F := basisVertex I S
  have h : Relations (post M.mkQ F) := by
    constructor
    · intro j x a
      apply (Submodule.Quotient.eq M).mpr
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨Short.axis x a j,rfl⟩)
    intro j t hj x a
    simp only [post,← map_add]
    apply (Submodule.Quotient.eq M).mpr
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨Short.pair x a j t hj,rfl⟩)
  have he : generated τ (post M.mkQ F) ≤ ⊥ := by
    rw [generated,Submodule.span_le]
    rintro _ ⟨z,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_bot,value,post_iter]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨z,rfl⟩)
  have hz := he (h.generated_mem hτ i p)
  rw [Submodule.mem_bot] at hz
  exact (Submodule.Quotient.mk_eq_zero _).mp hz

theorem exhaustive (I : Type*) [DecidableEq I] [Fintype I]
    (hτ : Submodule.span ℚ (Set.range τ) = ⊤) : basicSpan I τ = ⊤ := by
  apply top_unique
  intro x hx; clear hx
  induction x using Finsupp.induction_linear with
  | zero => exact (basicSpan _ _).zero_mem
  | add _ _ h h' => exact (basicSpan _ _).add_mem h h'
  | single p z =>
    rcases p with ⟨x,i⟩
    have hu := (basicSpan I τ).smul_mem z (vertex_span hτ i x)
    simpa only [basisVertex,Finsupp.smul_single_one] using hu

/-- Two finite signed sums, one of short edge boundaries and the
other of the remaining differences with a single rationally scaled
parameter. Equality holds in the free group before taking any quotient. -/
theorem decompose (hτ : Submodule.span ℚ (Set.range τ) = ⊤) (x : Vertices I S) :
    ∃ (c : Short I S →₀ ℤ) (b : Labels I τ →₀ ℤ),
      (c.sum fun e z => z • shortBoundary (basisVertex I S) e) +
      (b.sum fun u z => z • value τ (basisVertex I S) u) = x := by
  have hx : x ∈ basicSpan I τ := by rw [exhaustive I hτ]; trivial
  obtain ⟨y,hy,z,hz,h⟩ := Submodule.mem_sup.mp hx
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
  obtain ⟨b,hb⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz
  exact ⟨c,b,by rw [hc,hb,h]⟩

end Nilsson.Affine.Edge
