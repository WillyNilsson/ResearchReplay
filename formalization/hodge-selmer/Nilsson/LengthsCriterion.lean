module

public import Nilsson.LengthsHeight
public import Nilsson.LengthsWidth

/-!
The two exact support statements of cor:allpowerssupport,
conditional on arithmetic parity and provision of the auxiliary pools.
-/
@[expose] public section
noncomputable section
namespace Nilsson.Hessian

open Filter Selmer Obstruction Weighted Lengths

attribute [local instance] Scheme.finite Record.h Record.g Record.finite

variable {J : Type} [DecidableEq J] [Fintype J] [Nonempty J]

structure ParityTest (J : Type) where
  V : Type
  [group : AddCommGroup V]
  [linear : Module F V]
  base : J
  twists : J → V
  trivial : twists base = 0
  localValues : Set (J → F)

attribute [local instance] ParityTest.group ParityTest.linear

def ParityTest.compatible (T : ParityTest J) (c : J → ℕ) :=
  ∃ δ ∈ T.localValues, ∃ l : T.V →ₗ[F] F, ∀ t,
    (↑(c t) : F) - ↑(c T.base) - δ t = l (T.twists t)

variable (S : Scheme J) (T : ParityTest J)

def Parities :=
  ∀ b : J → ℕ, Holds S (fun t X => Dim X (b t)) → T.compatible b

def Realizations :=
  ∀ d c : J → ℕ, (∀ t, Even (d t)) → (∀ t, c t ≤ 1) → T.compatible c →
    ∀ L, ∃ m ≥ L, Available S d c m

omit [DecidableEq J] [Fintype J] [Nonempty J] in
theorem holds_some {p : J → Record → Prop} (h : Holds S p) :
    ∃ (x : ℝ) (y : S.Y x), ∀ t, p t (S.A x y t) := by
  by_contra hn
  have he (x : ℝ) : Nat.card {y // ∀ t, p t (S.A x y t)} = 0 := by
    have _ : IsEmpty {y // ∀ t, p t (S.A x y t)} := ⟨fun y => hn ⟨x,y.val,y.property⟩⟩
    exact Nat.card_of_isEmpty
  simp [Holds,proportion,he] at h

omit [DecidableEq J] [Fintype J] [Nonempty J] in
theorem holds_mono {p q : J → Record → Prop} (h : Holds S p)
    (hq : ∀ t X, p t X → q t X) : Holds S q := by
  refine height_transfer _ _ S.total h ?_ S.positive 1 1 zero_lt_one zero_lt_one
    (Eventually.of_forall fun x => by simp) 1 zero_lt_one ?_
  · filter_upwards [S.upper] with x hx
    exact (Nat.card_le_card_of_injective Subtype.val
      (Subtype.val_injective : Function.Injective (Subtype.val : {y // ∀ t, q t (S.A x y t)} → S.Y x))).trans hx
  refine Eventually.of_forall fun x => ?_
  rw [mul_one,one_mul]
  apply Nat.card_le_card_of_injective (fun y => ⟨y.val,fun t => hq t _ (y.property t)⟩)
  exact fun _ _ he => Subtype.ext (congrArg (fun z : {y // ∀ t, q t (S.A x y t)} => z.val) he)

theorem quotient_iff (hp : Parities S T) (hr : Realizations S T)
    (G : J → Type) [∀ t, AddCommGroup (G t)] [∀ t, Finite (G t)]
    (hg : ∀ t, Primary (G t)) (c : J → ℕ) (hc : ∀ t, c t ≤ 1) :
    Holds S (fun t X => attains X (G t) (c t)) ↔ T.compatible c := by
  constructor
  · intro h
    have h' := holds_mono S (q := fun t X => Dim X (width (G t)+c t)) h
      (fun t X => dimension_quotient X (G t) (c t))
    obtain ⟨δ,hδ,l,hs⟩ := hp (fun t => width (G t) + c t) h'
    have hw (t : J) : (↑(width (G t) + c t) : F) = ↑(c t) := by
      rw [width,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      simp only [show (2 : F) = 0 by decide,zero_mul,zero_add]
    exact ⟨δ,hδ,l,fun t => by simpa only [hw] using hs t⟩
  intro h
  obtain ⟨L,hL⟩ := common_power G hg
  obtain ⟨m,hm,ha⟩ := hr (fun t => width (G t)) c
    (fun t => ⟨_,Nat.two_mul _⟩) hc h L
  exact joint_quotients G c S hc (fun t x =>
    enlarge (Nat.add_le_add_right hm 2) (hL t x)) ha

variable {ι : J → Type} [∀ t, Fintype (ι t)]

theorem level_iff (hp : Parities S T) (hr : Realizations S T)
    (d : ∀ t, ι t → ℕ) (hd : ∀ t i, 0 < d t i) (L : ℕ) (hl : 0 < L) :
    Holds S (fun t => HasLevel (d t) L) ↔
      (∀ t, Paired L (d t)) ∧ T.compatible (fun t => Fintype.card (ι t)) := by
  constructor
  · intro h
    obtain ⟨x,y,hy⟩ := holds_some S h
    have hd' (t : J) := from_level (d t) (hd t) hl (S.A x y t) (hy t)
    refine ⟨fun t => (hd' t).1,?_⟩
    exact hp _ (holds_mono S h (fun t X => dimension_level (d t) (hd t) hl X))
  rintro ⟨h,hs⟩
  let c := fun t => Fintype.card (ι t) % 2
  have hc : ∀ t, c t ≤ 1 := fun t => by unfold c; omega
  have hc' : T.compatible c := by
    have he (t : J) : (↑(c t) : F) = ↑(Fintype.card (ι t)) :=
      (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.mod_modEq _ _)
    obtain ⟨δ,hδ,l,heq⟩ := hs
    exact ⟨δ,hδ,l,fun t => by rw [he,he]; exact heq t⟩
  choose G ag fg hk hu using fun t => (occurs_iff _ _ _).mp
    ((minimal (d t) (hd t) L hl).mpr (h t))
  let d' (t : J) := Fintype.card (ι t) - c t
  have hw (t : J) : d' t = width (G t) := by
    have hu' := shape_width (d t) (hd t) hl (G t) (c t) (hu t).some
    unfold d'
    omega
  obtain ⟨m,hm,ha⟩ := hr d' c (fun t => by rw [hw]; exact ⟨_,Nat.two_mul _⟩) hc hc' L
  rw [funext hw] at ha
  refine quotient_proportion G c S hc (fun t x =>
    enlarge (hm.trans (Nat.le_add_right _ _)) (hk t x)) ha _ ?_
  intro t X ha
  obtain ⟨e⟩ := attains_level X ha (hk t)
  exact ⟨e.trans (hu t).some.symm⟩

end Nilsson.Hessian
