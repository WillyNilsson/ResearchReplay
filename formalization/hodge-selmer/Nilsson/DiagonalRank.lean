module

public import Nilsson.QuadraticBias

/-!
A dense set of small-rank slices forces the diagonal of a symmetric
binary bilinear map to have bounded rank.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Digits

open Module Finset
open scoped Classical fwdDiff

variable {E W : Type} [AddCommGroup E] [AddCommGroup W]
  [Module (ZMod 2) E] [Module (ZMod 2) W] [Fintype E] [Fintype W]

abbrev Rank₂ (A : E →ₗ[ZMod 2] W) := finrank (ZMod 2) (LinearMap.range A)

omit [Fintype W] in
theorem rank₂_add (A B : E →ₗ[ZMod 2] W) :
    Rank₂ (A+B) ≤ Rank₂ A + Rank₂ B :=
  (Submodule.finrank_mono (LinearMap.range_add_le A B)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

omit [Fintype E] in
theorem projection (P : Submodule (ZMod 2) E) :
    ∃ f : E →ₗ[ZMod 2] P, ∀ x ∈ P, f x = 0 → x = 0 := by
  obtain ⟨f,hf⟩ := LinearMap.exists_extend (LinearMap.id : P →ₗ[ZMod 2] P)
  refine ⟨f,fun x hx he => ?_⟩
  have hh : f x = (⟨x,hx⟩ : P) := DFunLike.congr_fun hf ⟨x,hx⟩
  exact congrArg Subtype.val (hh.symm.trans he)

theorem low_collision (A : E →ₗ[ZMod 2] W) (S : Set E)
    {t r n : ℕ} (u : Fin n → E →ₗ[ZMod 2] W)
    (hu : ∀ i, Rank₂ (u i) ≤ r) (P : Submodule (ZMod 2) W)
    (hp : finrank (ZMod 2) P ≤ n)
    (hd : Fintype.card E ≤ t * Fintype.card S)
    (hr : t + (r+1)*n < Rank₂ A) :
    ∃ x ∈ S, ∃ y ∈ S, (∀ i, u i (x+y) = 0) ∧ A (x+y) ∉ P := by
  obtain ⟨f,hf⟩ := projection (LinearMap.ker A)
  obtain ⟨g,hg⟩ := projection P
  let m : S → (∀ i, LinearMap.range (u i)) × P × LinearMap.ker A :=
    fun x => (fun i => (u i).rangeRestrict x.val,g (A x.val),f x.val)
  have hc : Fintype.card (∀ i, LinearMap.range (u i)) ≤ 2^(r*n) := by
    rw [Fintype.card_pi]
    have he (i : Fin n) : Fintype.card (LinearMap.range (u i)) ≤ 2^r := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
      exact Nat.pow_le_pow_right (by decide) (hu i)
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_mul] using
      Finset.prod_le_prod (s := Finset.univ) (fun i _ => he i)
  have hb : Fintype.card ((∀ i, LinearMap.range (u i)) × P × LinearMap.ker A) <
      Fintype.card S := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le t)
    apply lt_of_lt_of_le _ hd
    rw [Fintype.card_prod,Fintype.card_prod,
      Module.card_eq_pow_finrank (K := ZMod 2) (V := P),
      Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker A),
      Module.card_eq_pow_finrank (K := ZMod 2) (V := E),ZMod.card,
      ← LinearMap.finrank_range_add_finrank_ker A]
    refine lt_of_le_of_lt (Nat.mul_le_mul (Nat.lt_two_pow_self (n := t)).le
      (Nat.mul_le_mul_right _ hc)) ?_
    rw [← pow_add,← pow_add,← pow_add]
    apply Nat.pow_lt_pow_right (by decide)
    unfold Rank₂ at hr
    rw [add_mul,one_mul] at hr
    omega
  obtain ⟨x,y,hxy,he⟩ := Fintype.exists_ne_map_eq_of_card_lt m hb
  refine ⟨x,x.property,y,y.property,fun i => ?_,fun ha => hxy (Subtype.ext ?_)⟩
  · have hi : u i x.val = u i y.val := congrArg Subtype.val (congrFun (congrArg Prod.fst he) i)
    rw [map_add,hi,ZModModule.add_self]
  have h₁ : g (A x.val) = g (A y.val) := congrArg (fun z => z.2.1) he
  have h₂ : f x.val = f y.val := congrArg (fun z => z.2.2) he
  have hA := hg _ ha (by rw [map_add,map_add,h₁,ZModModule.add_self])
  have hz := hf (x.val+y.val) (LinearMap.mem_ker.mpr hA) (by rw [map_add,h₂,ZModModule.add_self])
  exact add_right_cancel (hz.trans (ZModModule.add_self y.val).symm)


variable (U : E →ₗ[ZMod 2] E →ₗ[ZMod 2] W) (A : E →ₗ[ZMod 2] W)
  (symm : ∀ x y, U x y = U y x) (S : Set E)
  {t r : ℕ} (hd : Fintype.card E ≤ t * Fintype.card S)
  (small : ∀ x ∈ S, Rank₂ (U x) ≤ r)
include symm hd small

theorem many_orthogonal (n : ℕ) (large : t + (2*r+1)*n < Rank₂ A) :
    ∃ v : Fin n → E, (∀ i, Rank₂ (U (v i)) ≤ 2*r) ∧
      (∀ i j, i ≠ j → U (v i) (v j) = 0) ∧ LinearIndependent (ZMod 2) (fun i => A (v i)) := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      linearIndependent_empty_type⟩
  | succ n ih =>
    have prev : t + (2*r+1)*n < Rank₂ A := by rw [Nat.mul_succ] at large; omega
    obtain ⟨v,hv,ho,hi⟩ := ih prev
    let P := Submodule.span (ZMod 2) (Set.range fun i => A (v i))
    have hp : finrank (ZMod 2) P ≤ n :=
      ((finrank_span_eq_card hi).trans (Fintype.card_fin n)).le
    obtain ⟨x,hx,y,hy,hu,ha⟩ := low_collision A S (fun i => U (v i)) hv P hp hd prev
    refine ⟨Fin.cons (x+y) v,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero,map_add,Nat.two_mul]
        exact (rank₂_add _ _).trans (Nat.add_le_add (small _ hx) (small _ hy))
      | succ i => simpa only [Fin.cons_succ] using hv i
    · intro i j
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact fun h => False.elim (h rfl)
        | succ j =>
          intro _
          rw [Fin.cons_zero,Fin.cons_succ,symm,hu]
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          intro _
          rw [Fin.cons_zero,Fin.cons_succ,hu]
        | succ j =>
          intro h
          rw [Fin.cons_succ,Fin.cons_succ]
          exact ho _ _ (fun e => h (congrArg Fin.succ e))
    rw [linearIndependent_finSucc]
    have he : Fin.tail (fun i => A ((Fin.cons (x+y) v : Fin (n+1) → E) i)) = fun i => A (v i) := by
      funext i
      simp only [Fin.tail,Fin.cons_succ]
    rw [he,Fin.cons_zero]
    exact ⟨hi,ha⟩


omit symm hd small [Fintype W] in
theorem separated_sums (diag : ∀ x, U x x = A x)
    {k m : ℕ} (v : Fin k × Fin m → E)
    (orth : ∀ i j, i ≠ j → U (v i) (v j) = 0)
    (indep : LinearIndependent (ZMod 2) (fun i => A (v i))) :
    ∃ z : Fin k → E, ∀ i j, i ≠ j → m ≤ Rank₂ (U (z i + z j)) := by
  let z := fun i => ∑ a, v (i,a)
  refine ⟨z,fun i j hij => ?_⟩
  let P := LinearMap.range (U (z i + z j))
  have hi := indep.comp (fun a : Fin m => (i,a)) (fun _ _ h => congrArg Prod.snd h)
  have he : Submodule.span (ZMod 2) (Set.range fun a => A (v (i,a))) ≤ P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    refine ⟨v (i,a),?_⟩
    rw [map_add,LinearMap.add_apply]
    have h₁ : U (z i) (v (i,a)) = A (v (i,a)) := by
      unfold z
      rw [map_sum,LinearMap.sum_apply,Finset.sum_eq_single a]
      · exact diag _
      · exact fun b _ h => orth _ _ (by simpa using h)
      · simp
    have h₂ : U (z j) (v (i,a)) = 0 := by
      unfold z
      rw [map_sum,LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun b _ => orth _ _ (fun h => hij (congrArg Prod.fst h).symm)
    rw [h₁,h₂,add_zero]
  exact ((finrank_span_eq_card hi).trans (Fintype.card_fin m)).symm.le.trans
    (Submodule.finrank_mono he)

def growBound (t r : ℕ) := t + (2*r+1) * ((t+1)*(2*r+1))

theorem diagonal_rank (diag : ∀ x, U x x = A x) : Rank₂ A ≤ growBound t r := by
  by_contra! h
  obtain ⟨v,_,ho,hi⟩ := many_orthogonal U A symm S hd small ((t+1)*(2*r+1)) h
  let e : (Fin (t+1) × Fin (2*r+1)) ≃ Fin ((t+1)*(2*r+1)) := finProdFinEquiv
  obtain ⟨z,hz⟩ := separated_sums U A diag (v ∘ e)
    (fun i j h => ho _ _ (e.injective.ne h)) (hi.comp e e.injective)
  let f : Fin (t+1) × S → E := fun x => z x.1 + x.2.val
  have hf : Function.Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    change z i + x.val = z j + y.val at he
    by_cases hij : i = j
    · subst j
      exact Prod.ext rfl (Subtype.ext (add_left_cancel he))
    have hu : z i + z j = x.val + y.val := by
      calc
        _ = z i + z j + (y.val+y.val) := by rw [ZModModule.add_self,add_zero]
        _ = (z j+y.val) + (z i+y.val) := by abel
        _ = x.val + y.val := by rw [← he,add_add_add_comm,ZModModule.add_self,zero_add]
    have hbad := hz i j hij
    rw [hu,map_add] at hbad
    have hle := hbad.trans ((rank₂_add _ _).trans
      (Nat.add_le_add (small _ x.property) (small _ y.property)))
    omega
  have he := (Fintype.card_le_of_injective f hf).trans hd
  rw [Fintype.card_prod,Fintype.card_fin,Nat.succ_mul] at he
  have hc : 0 < Fintype.card E := Fintype.card_pos
  have hp : 0 < Fintype.card S := Nat.pos_of_mul_pos_left (hc.trans_le hd)
  omega
end Nilsson.Digits
