module

public import Nilsson.AllRanksExact

/-!
# Union bound over all d-dimensional subspaces of the kernel

Mark a frame in each exceptional kernel and let GL_d change its
basis. Prescribe arbitrary values on that frame by linear extension.
The resulting map together with the frame recovers the original data.
This gives the Gaussian-binomial union bound without any independence
assumption between the events for different subspaces.
-/

@[expose] public section
noncomputable section

namespace Nilsson.AllRanks
open LinearMap Module

variable (k V W : Type*) [Field k]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

theorem frame_encoding (E : Type*) [AddCommGroup E] [Module k E] [Finite E]
    [Finite V] [Finite W] :
    Nat.card {f : V →ₗ[k] W // finrank k E ≤ finrank k (ker f)} *
      Nat.card (E ≃ₗ[k] E) * Nat.card (E →ₗ[k] W) ≤
      Nat.card (V →ₗ[k] W) * Nat.card (Injections k E V) := by
  let := finite_maps k V W
  let := finite_maps k E V
  let Bad := {f : V →ₗ[k] W // finrank k E ≤ finrank k (ker f)}
  have existsFrame (f : Bad) :
      ∃ i : Injections k E V, ∀ x, f.val (i.val x) = 0 := by
    obtain ⟨i,hi⟩ := finrank_le_iff_exists_linearMap.mp f.property
    exact ⟨⟨(ker f.val).subtype.comp i,Subtype.val_injective.comp hi⟩,
      fun x => mem_ker.mp (i x).property⟩
  choose i hi using existsFrame
  have extendsFrame (x : Injections k E V) (b : E →ₗ[k] W) :
      ∃ g : V →ₗ[k] W, ∀ t, g (x.val t) = b t := by
    obtain ⟨s,hs⟩ := x.val.exists_leftInverse_of_injective (ker_eq_bot.mpr x.property)
    exact ⟨b.comp s,fun t => congrArg b (DFunLike.congr_fun hs t)⟩
  choose g hg using extendsFrame
  let D := (Bad × (E ≃ₗ[k] E)) × (E →ₗ[k] W)
  let frame (d : D) : Injections k E V :=
    ⟨(i d.1.1).val.comp d.1.2.toLinearMap,(i d.1.1).property.comp d.1.2.injective⟩
  let encode (d : D) : (V →ₗ[k] W) × Injections k E V :=
    (d.1.1.val + g (frame d) d.2,frame d)
  have read (d : D) (t : E) : (encode d).1 ((encode d).2.val t) = d.2 t := by
    change (d.1.1.val + g (frame d) d.2) ((frame d).val t) = d.2 t
    rw [LinearMap.add_apply, hg]
    rw [show d.1.1.val ((frame d).val t) = 0 from hi d.1.1 (d.1.2 t),zero_add]
  have hinj : Function.Injective encode := by
    intro a b h
    have he : frame a = frame b := congrArg Prod.snd h
    have hb : a.2 = b.2 := by
      ext t
      rw [← read a, h, read]
    have hf : a.1.1 = b.1.1 := by
      have hh : a.1.1.val + g (frame a) a.2 = b.1.1.val + g (frame b) b.2 :=
        congrArg Prod.fst h
      rw [he,hb] at hh
      exact Subtype.ext (add_right_cancel hh)
    have hu : a.1.2 = b.1.2 := by
      ext t
      have hh : (i a.1.1).val (a.1.2 t) = (i b.1.1).val (b.1.2 t) :=
        congrArg (fun x => x.val t) he
      rw [hf] at hh
      exact (i b.1.1).property hh
    exact Prod.ext (Prod.ext hf hu) hb
  have H := Nat.card_le_card_of_injective encode hinj
  simpa only [D,Bad,Nat.card_prod] using H

variable [Finite k] [Finite V] [Finite W]

theorem kernel_bound (d : ℕ) :
    Nat.card {f : V →ₗ[k] W // finrank k (range f) + d ≤ finrank k V} *
      ways (Nat.card k) d d * Nat.card k ^ (d * finrank k W) ≤
      Nat.card (V →ₗ[k] W) * ways (Nat.card k) (finrank k V) d := by
  have h := frame_encoding k V W (Fin d → k)
  rw [automorphism_count,uniform_map_count k (Fin d → k) W,injections_count,
    finrank_pi,Fintype.card_fin] at h
  have he (f : V →ₗ[k] W) : d ≤ finrank k (ker f) ↔
      finrank k (range f) + d ≤ finrank k V := by
    have hf := f.finrank_range_add_finrank_ker
    omega
  simp_rw [he] at h
  exact h

omit [Finite k] in
theorem transpose_count (P : ℕ → Prop) :
    Nat.card {f : V →ₗ[k] W // P (finrank k (range f))} =
    Nat.card {f : W →ₗ[k] V // P (finrank k (range f))} := by
  let e := (LinearMap.toMatrix (finBasis k V) (finBasis k W)).trans
    ((Matrix.transposeLinearEquiv _ _ k k).trans (Matrix.toLin (finBasis k W) (finBasis k V)))
  apply Nat.card_congr
  refine e.toEquiv.subtypeEquiv ?_
  intro f
  let b := finBasis k W
  let c := finBasis k V
  let A := LinearMap.toMatrix c b f
  change _ ↔ P (finrank k (range (Matrix.toLin b c A.transpose)))
  rw [← Matrix.rank_eq_finrank_range_toLin,Matrix.rank_transpose,
    Matrix.rank_eq_finrank_range_toLin A b c]
  unfold A
  rw [Matrix.toLin_toMatrix]

/-- At d=1 this is the exact projective-line union bound. -/
theorem frame_bound (d : ℕ) :
    let m := min (finrank k V) (finrank k W)
    let n := max (finrank k V) (finrank k W)
    Nat.card {f : V →ₗ[k] W // finrank k (range f) + d ≤ m} *
      ways (Nat.card k) d d * Nat.card k ^ (d*n) ≤
      Nat.card (V →ₗ[k] W) * ways (Nat.card k) m d := by
  dsimp only
  rcases le_total (finrank k V) (finrank k W) with h | h
  · rw [min_eq_left h,max_eq_right h]
    exact kernel_bound k V W d
  rw [min_eq_right h,max_eq_left h,transpose_count k V W (fun r => r+d ≤ finrank k W)]
  have he : Nat.card (V →ₗ[k] W) = Nat.card (W →ₗ[k] V) := by
    rw [uniform_map_count,uniform_map_count,Nat.mul_comm]
  rw [he]
  exact kernel_bound k W V d

end Nilsson.AllRanks
end
