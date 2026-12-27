import Kalton.Pieces

/-!
# Weak limits in varying block subspaces

Finite families of coordinates allow simultaneous corrections tending
to zero in norm. We never use a bound uniform over the finite families.
-/
noncomputable section
open Set Filter Topology
namespace Kalton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {J : Type*} {U : Ultrafilter J} {X Y : J → E} {x y : E}

/-- Weak convergence against the full dual, convenient for compositions. -/
def Weakly (U : Ultrafilter J) (X : J → E) (x : E) : Prop :=
  ∀ g : StrongDual ℝ E, Tendsto (fun i ↦ g (X i)) U (𝓝 (g x))

theorem weakly_exists (hr : ReflexiveSpace E) (h : NormBounded X) (U : Ultrafilter J) :
    ∃ x, Weakly U X x := by
  obtain ⟨M,_,hM⟩ := h
  obtain ⟨w, hw⟩ := dual_lim (fun i ↦ NormedSpace.inclusionInDoubleDual ℝ E (X i))
    M (fun i ↦ (NormedSpace.double_dual_bound ℝ E (X i)).trans (hM i)) U
  obtain ⟨x, rfl⟩ := hr w
  exact ⟨x,fun g ↦ hw g⟩

namespace Weakly

theorem of_norm (h : Tendsto X U (𝓝 x)) : Weakly U X x :=
  fun g ↦ (g.continuous.tendsto x).comp h

theorem comp (h : Weakly U X x) (T : E →L[ℝ] E) : Weakly U (fun i ↦ T (X i)) (T x) :=
  fun g ↦ h (g.comp T)

theorem sub (h : Weakly U X x) (k : Weakly U Y y) : Weakly U (fun i ↦ X i - Y i) (x-y) := by
  intro g
  simp only [map_sub]
  exact (h g).sub (k g)

theorem norm_le (h : Weakly U X x) {r : ℝ} (hr : ∀ᶠ i in U, ‖X i‖ ≤ r) : ‖x‖ ≤ r := by
  obtain ⟨f,hf⟩ := norming x
  rw [← hf]
  apply le_of_tendsto (h (ev f))
  exact hr.mono (fun _ hi ↦ (le_abs_self _).trans ((ev_le f _).trans hi))

theorem eq (h : Weakly U X x) (k : Weakly U Y y) (e : X =ᶠ[U] Y) : x = y := by
  obtain ⟨f,hf⟩ := norming_sub x y
  have he := tendsto_nhds_unique_of_eventuallyEq (h (ev f)) (k (ev f))
    (e.mono (fun _ hi ↦ congrArg (ev f) hi))
  rw [he,sub_self] at hf
  exact sub_eq_zero.mp (norm_eq_zero.mp hf.symm)

end Weakly

namespace Bands
variable (B : Bands E)

theorem weak_space {a : J → Set B.I} {A : Set B.I} (ha : Settles U a A)
    (hx : Weakly U X x) (hX : ∀ᶠ i in U, X i ∈ B.space (a i)) : x ∈ B.space A := by
  intro k hk
  apply (hx.comp (B.p k)).eq (Weakly.of_norm (X := fun _ ↦ 0) tendsto_const_nhds)
  filter_upwards [hX,ha k] with i hi he
  exact hi k (fun h ↦ hk (he.mp h))

theorem weak_block (hx : Weakly U X x) (hb : NormBounded X) (k : B.I) :
    Tendsto (fun i ↦ B.p k (X i)) U (𝓝 (B.p k x)) := by
  obtain ⟨M,_,hM⟩ := hb
  have h (i : J) : B.p k (X i) ∈ B.space {k} :=
    fun j hj ↦ B.orth j k (fun he ↦ hj (mem_singleton_iff.mpr he)) _
  obtain ⟨z,_,hz⟩ := B.finite_limit U (finite_singleton _) h (M := ‖B.p k‖ * M)
    (fun i ↦ ((B.p k).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM i) (norm_nonneg _)))
  have he := (Weakly.of_norm hz).eq (hx.comp (B.p k)) EventuallyEq.rfl
  rwa [he] at hz

theorem correct (hx : Weakly U X x) (hb : NormBounded X) {A : Set B.I} (ha : A.Finite) :
    ∃ Z : J → E, Tendsto Z U (𝓝 0) ∧ ∀ i, ∀ k ∈ A, B.p k (Z i) = B.p k (X i - x) := by
  induction A,ha using Set.Finite.induction_on with
  | empty => exact ⟨fun _ ↦ 0,tendsto_const_nhds,by simp⟩
  | @insert k s _ _ ih =>
    obtain ⟨Z,hZ,h⟩ := ih
    let W := fun i ↦ Z i + (B.p k (X i - x) - B.p k (Z i))
    have ht : Tendsto (fun i ↦ B.p k (X i - x)) U (𝓝 0) := by
      simpa only [map_sub,sub_self] using (B.weak_block hx hb k).sub_const (B.p k x)
    have hu : Tendsto (fun i ↦ B.p k (Z i)) U (𝓝 0) := by
      simpa only [Function.comp_def,map_zero] using ((B.p k).continuous.tendsto _).comp hZ
    refine ⟨W,by simpa only [W,sub_zero,add_zero] using hZ.add (ht.sub hu),?_⟩
    intro i j hj
    unfold W
    rw [map_add,map_sub]
    by_cases hkj : j = k
    · subst j
      rw [B.proj,B.proj,add_sub_cancel]
    rw [B.orth j k hkj, B.orth j k hkj, sub_zero,add_zero]
    exact h i j ((mem_insert_iff.mp hj).resolve_left hkj)

end Bands
end Kalton
