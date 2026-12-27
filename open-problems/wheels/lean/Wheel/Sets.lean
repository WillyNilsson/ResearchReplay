import Wheel.Finite

namespace Wheel
open Metric Finset
noncomputable section

/-- Smaller-diameter subsets, with repetitions and at least k-fold coverage. -/
def BorsukCover (S : Set Pt) (m k : ℕ) : Prop :=
  ∃ U : Fin m → Set Pt, (∀ i, U i ⊆ S ∧ diam (U i) < diam S) ∧
    ∀ x ∈ S, ∃ A : Finset (Fin m), k ≤ A.card ∧ ∀ i ∈ A, x ∈ U i

def borsuk (S : Set Pt) (k : ℕ) : ℕ := sInf {m | BorsukCover S m k}

def fracBorsuk (S : Set Pt) : ℝ :=
  sInf {r : ℝ | ∃ k : ℕ, 0<k ∧ r=(borsuk S k:ℝ)/k}

/-- Four mutually diametral points. -/
def HasTetrahedron (S : Set Pt) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
    dist a b=diam S ∧ dist a c=diam S ∧ dist a d=diam S ∧
    dist b c=diam S ∧ dist b d=diam S ∧ dist c d=diam S

def HasTriangle (S : Set Pt) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S,
    dist a b=diam S ∧ dist b c=diam S ∧ dist c a=diam S

variable {S : Set Pt} {m k : ℕ}

def scaled (hS : S.Finite) (hd : 0<diam S) : Config S where
  p x := (diam S)⁻¹ • x.val
  inj := by
    intro x y he
    apply Subtype.ext
    have H := congrArg (fun q : Pt => diam S • q) he
    simpa [smul_smul,hd.ne'] using H
  small := by
    intro x y
    rw [←smul_sub,norm_smul_of_nonneg (by positivity),← dist_eq_norm,
      inv_mul_le_iff₀ hd,mul_one]
    exact dist_le_diam_of_mem hS.isBounded x.property y.property

theorem scaled_edge (hS : S.Finite) (hd : 0<diam S) (x y : S) :
    (scaled hS hd).E x y ↔ dist x.val y.val=diam S := by
  simp only [Config.E, Config.dir, scaled, ← smul_sub,
    norm_smul_of_nonneg (inv_nonneg.mpr hd.le), ← dist_eq_norm]
  rw [mul_comm,←div_eq_mul_inv,div_eq_iff hd.ne',one_mul]

theorem scaled_tet (hS : S.Finite) (hd : 0<diam S) :
    Tet (scaled hS hd).E ↔ HasTetrahedron S := by
  simp only [Tet,scaled_edge,HasTetrahedron]
  constructor
  · rintro ⟨a,b,c,d,h⟩
    exact ⟨a,a.property,b,b.property,c,c.property,d,d.property,h⟩
  · rintro ⟨a,ha,b,hb,c,hc,d,hd',h⟩
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd'⟩,h⟩

theorem finite_lt_diam {T : Set Pt} (hT : T.Finite) {r : ℝ} (hr : 0<r)
    (h : ∀ x ∈ T, ∀ y ∈ T, dist x y < r) : diam T < r := by
  rcases T.eq_empty_or_nonempty with h'|h'
  · simpa [h']
  have hc : Continuous (fun p : Pt × Pt => dist p.1 p.2) := continuous_fst.dist continuous_snd
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,H⟩ :=
    (hT.prod hT).isCompact.exists_isMaxOn (h'.prod h') hc.continuousOn
  apply lt_of_le_of_lt _ (h x hx y hy)
  exact diam_le_of_forall_dist_le dist_nonneg
    (fun u hu v hv => H (a := (u,v)) ⟨hu,hv⟩)

theorem borsukCover_iff (hS : S.Finite) (hd : 0<diam S) :
    BorsukCover S m k ↔ Cover (scaled hS hd).E m k := by
  classical
  constructor
  · rintro ⟨U,hU,H⟩
    choose A hA using H
    refine ⟨fun x => A x x.property,fun x => (hA x x.property).1,?_⟩
    intro x y he
    apply disjoint_left.mpr
    intro i hi hj
    have hx := (hA x x.property).2 i hi
    have hy := (hA y y.property).2 i hj
    have h := dist_le_diam_of_mem (hS.subset (hU i).1).isBounded hx hy
    rw [(scaled_edge hS hd x y).mp he] at h
    exact (hU i).2.not_ge h
  · rintro ⟨L,hL,hD⟩
    let U : Fin m → Set Pt := fun i => {x | ∃ hx : x ∈ S, i ∈ L ⟨x,hx⟩}
    have hs (i : Fin m) : U i ⊆ S := by
      rintro x ⟨hx,_⟩
      exact hx
    refine ⟨U,?_,?_⟩
    · intro i
      refine ⟨hs i,finite_lt_diam (hS.subset (hs i)) hd ?_⟩
      rintro x ⟨hx,hi⟩ y ⟨hy,hj⟩
      apply lt_of_le_of_ne (dist_le_diam_of_mem hS.isBounded hx hy)
      intro he
      have e := (scaled_edge hS hd ⟨x,hx⟩ ⟨y,hy⟩).2 he
      exact disjoint_left.mp (hD e) hi hj
    · intro x hx
      exact ⟨L ⟨x,hx⟩,hL _,fun i hi => ⟨hx,hi⟩⟩

end
end Wheel

