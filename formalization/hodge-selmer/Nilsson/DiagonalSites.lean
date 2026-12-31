module

public import Nilsson.DiagonalControls
public import Nilsson.CosetResult

/-!
The same selected tuples and translated controls now give a joint
solution at every depth from the arithmetic input alone.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian

open Obstruction Weighted Selmer Digits Module
open scoped Classical fwdDiff

attribute [local instance] Fiber.g Fiber.r Fiber.c Fiber.a
  Rows.finite Source.uGroup Source.zGroup Source.uModule Source.zModule
  Frame.uGroup Frame.zGroup Frame.uModule Frame.zModule
  EntryData.xGroup EntryData.yGroup

variable {J : Type} [Fintype J] [DecidableEq J] {I : J → Type} [∀ t, LinearOrder (I t)]
  [∀ t, Fintype (I t)] {L : ℕ}

theorem direct_relative (P : ∀ t, Plan (I t) (L+2)) :
    ∃ n : ℕ, ∀ (W : J → Type) [∀ t, AddCommGroup (W t)] [∀ t, Module F (W t)]
      [∀ t, Fintype (W t)], (∀ t, n ≤ finrank F (W t)) →
      ∀ Q : ∀ t, Source (Controls W) (W t), First Q →
      ∃ ω : Sample I W, ∀ (B : Type) [Fintype B] [DecidableEq B]
        (Y : Bits B → ∀ t, Fiber (I t) (L+2)) (f : Controls W →ₗ[F] Bits B)
        (T : ∀ t, Switch (Q t).frame)
        (E : ∀ t i k, k < i → EntryData (Q t) (T t) L B ((ω t).val k) ((ω t).val i)
          (fun s => (Y s t).S.M k i)),
      (∀ t i k h A j, (E t i k h).σ j (f A) = (Q t).rows.χ j A) →
      ∃ A, ∀ t, (P t).success (Y (f A) t) := by
  obtain ⟨n,hn⟩ := all_controls P
  refine ⟨n,?_⟩
  intro W _ _ _ dim Q hf
  have hd (t : J) (A : Controls W) : (Q t).frame.b A A = (A t).val := by
    ext y x
    exact ((Q t).frame.b_diag A y x).trans (hf t A y x)
  obtain ⟨ω,hω⟩ := hn W dim (fun t => (Q t).frame.b) (fun t => (Q t).frame.b_symm) hd
  refine ⟨ω,?_⟩
  intro B _ _ Y f T E aligned
  let v : ∀ t, I t → W t := fun t => (ω t).val
  let U := allowed I W v
  let K := Fin (finrank F U)
  let e : ↥U ≃ₗ[F] Bits K := (Module.finBasis F U).equivFun
  let g : Bits K →ₗ[F] Bits B := (f.comp U.subtype).comp e.symm.toLinearMap
  let D := fun t i k h => (E t i k h).restrict g
  choose A hA using fun t => extend_upper (ω t).val (ω t).property
    (fun k i => (↑((P t).entry k i) : F) - ↑((Y 0 t).S.M k i))
  have start (t : J) (i k : I t) (h : k < i) (s : Bits K) :
      (Y (f A + g s) t).S.M k i ≡ (P t).entry k i [MOD 2] := by
    let a := (e.symm s).val
    have eq : f A + g s = f (A+a) := (map_add f A a).symm
    rw [eq]
    have he := (E t i k h).variation (f (A+a)) (A+a) (aligned t i k h (A+a))
    rw [hf] at he
    change _ = _ + ((A t).val (v t k) (v t i) + (a t).val (v t k) (v t i)) at he
    have hz : (a t).val (v t k) (v t i) = 0 := (e.symm s).property t k (v t i)
    rw [hz,add_zero] at he
    exact (ZMod.natCast_eq_natCast_iff ..).mp (he.trans (by
      change _ + (A t).val ((ω t).val k) ((ω t).val i) = _
      rw [hA t i k h,add_sub_cancel]))
  have agree (t : J) (i k : I t) (h : k < i) (a : U) (j : (Q t).rows.J) :
      (D t i k h).σ j (e a) = (Q t).rows.χ j a.val := by
    change (E t i k h).σ j (f (e.symm (e a)).val) = _
    rw [e.symm_apply_apply]
    exact aligned t i k h a.val j
  have invariant (t : J) (i k : I t) (h : k < i) (s : Bits K) :
      ∃ z, (D t i k h).residual s - (D t i k h).residual 0 = (4 : ℕ) • z := by
    obtain ⟨a,rfl⟩ := e.surjective s
    exact (D t i k h).unchanged _ a.val (agree t i k h a) (kills_column Q hf v a t i)
  obtain ⟨s,hs⟩ := hω K (fun a => Y (f A + g a)) e.toLinearMap
    (fun p => ((E p.1 _ _ p.2.property.1).affine_good (f A) g))
    (by
      intro p s
      apply ((start p.1 _ _ p.2.property.1 s).dvd_iff (dvd_refl _)).mpr
      unfold Plan.entry
      split
      · exact dvd_pow_self 2 p.2.property.2.ne'
      exact dvd_zero _)
    (by
      intro p a b
      let t := p.1
      let k := p.2.val.1
      let i := p.2.val.2
      have h := p.2.property.1
      have row (u : U) (w : W t) :
          (Q t).test (v t k) ((Q t).rows.L u.val ((Q t).w w)) = 0 :=
        (hf t _ _ _).trans (u.property t k w)
      have hm := ((D t i k h).relative_selected (invariant t i k h)).2
        (e a) (e b) a.val b.val (agree t i k h a) (agree t i k h b)
        (row a) (row b) (kills_column Q hf v a t i) (kills_column Q hf v b t i)
      exact ((E t i k h).shifted_comparison (f A) g (e a) (e b)).trans hm)
    (fun s t i k h _ => start t i k h s)
  refine ⟨A + (e.symm s).val,?_⟩
  rw [map_add]
  exact hs


variable [Nonempty J]

theorem direct_sites (P : ∀ t, Plan (I t) (L+2)) :
    SiteSuccess P := by
  obtain ⟨n,hn⟩ := direct_relative P
  refine ⟨max n 2,?_⟩
  intro h hh W _ _ _ dim Q hf R _ _ e he Places eval available
  obtain ⟨ω,hω⟩ := hn W (fun t => by rw [dim t]; omega) Q hf
  obtain ⟨g,hg⟩ := common_rows ω e he dim
  obtain ⟨p,hp⟩ := hg.primes eval available
  have ha : Across ω e (fun i => eval (p i)) := by simpa only [hp] using hg
  refine ⟨ω,p,ha,?_⟩
  intro S matchRows
  have H := ha.basis Q (fun t => hf.injective t (by rw [dim t]; omega)) S matchRows
  choose b hb using fun t => (H t).2
  refine ⟨fun t => (H t).1,b,hb,?_⟩
  intro B _ _ Y f
  exact hω B Y f (fun t => (S t).comparison (H t).1)


theorem direct_bits (P : ∀ t, Plan (I t) (L+2)) : BitSuccess P :=
  from_sites P (direct_sites P)

theorem direct_density (P : ∀ t, Plan (I t) (L+2)) : DenseSuccess P :=
  dense_of_success P (direct_bits P)

theorem direct_counts (P : ∀ t, Plan (I t) (L+2)) : Counts P :=
  counts_of_dense P (direct_density P)

theorem direct_height (P : ∀ t, Plan (I t) (L+2)) : HeightConclusion P :=
  height_of_counts P (direct_counts P)

end Nilsson.Hessian
