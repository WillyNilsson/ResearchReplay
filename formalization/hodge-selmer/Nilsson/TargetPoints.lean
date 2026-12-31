module

public import Nilsson.TargetModel
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
Rank zero and the prescribed quotient from exactness of the
map on point classes modulo two.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Selmer

open Module

section Points

variable (E : Type) [AddCommGroup E] [AddGroup.FG E]

theorem finite_of_doubling (h : ∀ x : E, ∃ y : E, (2 : ℕ) • y = x) : Finite E := by
  obtain ⟨n,ι,fi,p,hp,d,⟨e⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod E
  cases n with
  | zero =>
    let _ : Unique (Fin 0 →₀ ℤ) := { uniq := by subsingleton }
    let _ : ∀ i, NeZero (p i ^ d i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
    exact Finite.of_equiv _ ((e.trans AddEquiv.uniqueProd).trans
      (DirectSum.addEquivProd _)).symm.toEquiv
  | succ n =>
    obtain ⟨y,hy⟩ := h (e.symm (Finsupp.single 0 1,0))
    have hu := congrArg e hy
    rw [map_nsmul,e.apply_symm_apply] at hu
    have hu' := DFunLike.congr_fun (congrArg Prod.fst hu) 0
    change (2 : ℕ) • ((e y).1 0) = (Finsupp.single (0:Fin (n+1)) (1:ℤ)) 0 at hu'
    simp only [Finsupp.single_eq_same,
      two_smul] at hu'
    omega

theorem point_conclusion (h : ∀ x : E, ∃ y : E, (2 : ℕ) • y = x) :
    Finite E ∧ finrank ℤ E = 0 ∧ ∀ x : E, (2 : ℕ) • x = 0 → x = 0 := by
  have hf := finite_of_doubling E h
  refine ⟨hf,finrank_eq_zero_of_rank_eq_zero (rank_eq_zero_iff.mpr ?_),?_⟩
  · intro x
    exact ⟨(Nat.card E : ℤ),by exact_mod_cast Nat.card_pos.ne',
      by rw [natCast_zsmul, card_nsmul_eq_zero']⟩
  intro x hx
  have hi : Function.Injective (fun y : E => (2 : ℕ) • y) := Finite.injective_iff_surjective.mpr h
  exact hi (hx.trans (smul_zero _).symm)

end Points

structure Observation where
  Points : Type
  Sha : Type
  [point : AddCommGroup Points]
  [fg : AddGroup.FG Points]
  [sha : AddCommGroup Sha]

attribute [local instance] Observation.point Observation.fg Observation.sha
  Fiber.g Fiber.a Model.ord Model.fin

variable {G : Type} [AddCommGroup G] {q : ℕ}

def Observation.goal (O : Observation) (G : Type) [AddCommGroup G] : Prop :=
  Finite O.Points ∧ finrank ℤ O.Points = 0 ∧
  (∀ x : O.Points, (2 : ℕ) • x = 0 → x = 0) ∧ Nonempty (O.Sha ≃+ G × G)

structure Identification (O : Observation) {I : Type} [LinearOrder I] (Y : Fiber I q) where
  quotient : Y.H ≃+ O.Sha
  κ : O.Points →+ Y.G
  image : ∀ x, Y.π (κ x) = 0
  exactness : ∀ x, κ x = 0 → ∃ y, (2 : ℕ) • y = x

theorem observe (T : Model G q) {O : Observation} {Y : Fiber T.I q}
    (ι : Identification O Y) (h : T.plan.success Y) : O.goal G := by
  obtain ⟨_,⟨e⟩,hi⟩ := h
  obtain ⟨hf,hr,h2⟩ := point_conclusion O.Points
    (fun x => ι.exactness x (hi ((ι.image x).trans (map_zero _).symm)))
  exact ⟨hf,hr,h2,⟨(ι.quotient.symm.trans e).trans (T.target.prodCongr T.target)⟩⟩


theorem common_power {J : Type} [Fintype J] (G : J → Type)
    [∀ t, AddCommGroup (G t)] [∀ t, Finite (G t)]
    (h : ∀ t, ∀ x : G t, ∃ d : ℕ, (2^d : ℕ) • x = 0) :
    ∃ L : ℕ, ∀ t, ∀ x : G t, (2^(L+2) : ℕ) • x = 0 := by
  let _ : ∀ t, Fintype (G t) := fun _ => Fintype.ofFinite _
  choose d hd using h
  let f : (Σ t, G t) → ℕ := fun p => d p.1 p.2
  let L := Finset.univ.sup f
  refine ⟨L,fun t x => ?_⟩
  have he : d t x ≤ L := Finset.le_sup (f := f) (Finset.mem_univ ⟨t,x⟩)
  obtain ⟨k,hk⟩ := pow_dvd_pow 2 (he.trans (Nat.le_add_right L 2))
  rw [hk,mul_comm,mul_smul,hd,smul_zero]

end Nilsson.Selmer
