module

public import Nilsson.GoldCochain
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Propagation of the final affine span in §10.4

The edge comparison has two explicit uses, one small-character conclusion
and, in the transvection case, exclusion of a character with constant
inertia one at split positions and zero at inert positions. Both concern
all characters in the support class, independently of any chosen pair.
-/

@[expose] public section
noncomputable section

namespace Nilsson.Goldfeld

abbrev Bit := ZMod 2

theorem Bit.twice (x : Bit) : x+x = 0 := by
  rw [← two_mul, show (2 : Bit) = 0 by decide, zero_mul]

theorem Bit.cases (x : Bit) : x = 0 ∨ x = 1 :=
  (show ∀ z : Bit, z = 0 ∨ z = 1 by decide) x

variable {Γ : Type*} [Mul Γ]

/-- Additive binary character. -/
def IsCharacter (x : Γ → Bit) : Prop := ∀ γ δ, x (γ*δ) = x γ + x δ

theorem IsCharacter.add {x y : Γ → Bit} (hx : IsCharacter x) (hy : IsCharacter y) :
    IsCharacter (x+y) := by
  intro γ δ
  simp only [Pi.add_apply, hx γ δ, hy γ δ]
  ring

/-- Each position is an ordered pair of inertia and Frobenius elements.
The support subgroup allows e.g. continuity and bounded ramification. -/
structure Sites (Γ : Type*) where
  large : Set (Γ × Γ)
  inert : Set (Γ × Γ)
  toggled : Set (Γ × Γ)
  r : Γ → Γ → Bit
  support : AddSubgroup (Γ → Bit)

namespace Sites
variable (S : Sites Γ)

def Homogeneous (x : Γ → Bit) : Prop :=
  ∀ τ F, (τ,F) ∈ S.large → x F = S.r τ F * x τ

def ZeroInert (x : Γ → Bit) : Prop := ∀ τ F, (τ,F) ∈ S.inert → x τ = 0

def Constant (x : Γ → Bit) (b : Bit) : Prop := ∀ τ F, (τ,F) ∈ S.large → x τ = b

/-- Arithmetic inputs, stated solely in terms of characters. In the first
case of origin, d is the twisting character after the normalization α=0.
The second case uses an inert anchor instead. -/
structure EdgeControl : Prop where
  small : ∀ x ∈ S.support, IsCharacter x → S.ZeroInert x →
    (∀ τ F, (τ,F) ∈ S.large → x τ = 0 ∧ x F = 0) →
    ∃ b, ∀ τ F, (τ,F) ∈ S.toggled → x τ = 0 ∧ x F = b
  origin :
    (∃ d ∈ S.support, IsCharacter d ∧ S.ZeroInert d ∧ S.Homogeneous d ∧
      S.Constant d 1 ∧ ∀ τ F, (τ,F) ∈ S.toggled → d τ = 1 ∧ d F = S.r τ F) ∨
    (∀ x ∈ S.support, IsCharacter x → S.ZeroInert x → S.Homogeneous x → ¬S.Constant x 1)

variable {S}

/-- A constant value on the large split list determines both inertia and
the homogeneous-row defect on all toggles up to one common bit. -/
theorem EdgeControl.constant_on_toggles (hc : S.EdgeControl)
    {x : Γ → Bit} {b : Bit} (hs : x ∈ S.support) (hx : IsCharacter x)
    (hi : S.ZeroInert x) (hr : S.Homogeneous x) (hb : S.Constant x b) :
    ∃ c, ∀ τ F, (τ,F) ∈ S.toggled → x τ = b ∧ x F = S.r τ F * x τ + c := by
  rcases Bit.cases b with rfl | rfl
  · have hz (τ F) (h : (τ,F) ∈ S.large) : x τ = 0 ∧ x F = 0 :=
      ⟨hb τ F h, by rw [hr τ F h, hb τ F h, mul_zero]⟩
    obtain ⟨c,he⟩ := hc.small x hs hx hi hz
    refine ⟨c, fun τ F ht => ?_⟩
    obtain ⟨hτ,hF⟩ := he τ F ht
    exact ⟨hτ, by rw [hτ, mul_zero, zero_add, hF]⟩
  rcases hc.origin with ⟨d,hd,dh,di,dr,db,dt⟩ | he
  · have zi : S.ZeroInert (x+d) := by
      intro τ F h
      rw [Pi.add_apply, hi τ F h, di τ F h, zero_add]
    have hz (τ F) (h : (τ,F) ∈ S.large) : (x+d) τ = 0 ∧ (x+d) F = 0 := by
      simp only [Pi.add_apply, hr τ F h, dr τ F h, hb τ F h, db τ F h, Bit.twice,
        and_self]
    obtain ⟨c,he⟩ := hc.small (x+d) (S.support.add_mem hs hd) (hx.add dh) zi hz
    refine ⟨c, fun τ F ht => ?_⟩
    obtain ⟨hτ,hF⟩ := he τ F ht
    obtain ⟨dτ,dF⟩ := dt τ F ht
    rw [Pi.add_apply, dτ] at hτ
    rw [Pi.add_apply, dF] at hF
    have xe : x τ = 1 := add_right_cancel (hτ.trans (Bit.twice 1).symm)
    refine ⟨xe, ?_⟩
    rw [xe, mul_one, ← hF, ← add_assoc, add_comm _ (x F), add_assoc, Bit.twice, add_zero]
  · exact (he x hs hx hi hr hb).elim

/-- Local row assumptions for the two second coordinates, before adding
them. The inhomogeneous bit Bχ is the same at each retained position.
At a toggle the new coefficient differs by one. -/
structure LocalRows (S : Sites Γ) (χ H H' : Γ → Bit) : Prop where
  large : ∀ τ F, (τ,F) ∈ S.large → χ F = S.r τ F * χ τ ∧
    ∃ B, H F = S.r τ F * H τ + B * χ τ ∧ H' F = S.r τ F * H' τ + B * χ τ
  inert : ∀ τ F, (τ,F) ∈ S.inert → χ τ = 0 ∧ H τ = χ F ∧ H' τ = χ F
  toggle : ∀ τ F, (τ,F) ∈ S.toggled → χ τ = 0 ∧ χ F = 0 ∧
    H F = S.r τ F * H τ ∧ H' F = (S.r τ F + 1) * H' τ

/-- The extra requirement used for affine span is that the first draw has
both inertia colors among the toggles. -/
structure LocalPair (S : Sites Γ) (χ H H' : Γ → Bit) : Prop extends S.LocalRows χ H H' where
  colors : ∀ b : Bit, ∃ τ F, (τ,F) ∈ S.toggled ∧ H τ = b


/-- The extra bit cannot be an affine function of χ after the vertical
match. This part uses both colors on the *first* draw, with no frequency
or color assumptions on the second draw. -/
theorem LocalPair.no_graph {χ H H' : Γ → Bit} (hl : S.LocalPair χ H H')
    (hc : S.EdgeControl) (hs : χ ∈ S.support) (ht : H+H' ∈ S.support)
    (hχ : IsCharacter χ) (hT : IsCharacter (H+H')) (a b : Bit) :
    ¬∀ τ F, (τ,F) ∈ S.large → H τ + H' τ = a * χ τ + b := by
  intro graph
  let x : Γ → Bit := fun γ => H γ + H' γ + a * χ γ
  have xs : x ∈ S.support := by
    rcases Bit.cases a with rfl | rfl
    · simpa only [x, zero_mul, add_zero] using (show (fun γ => H γ + H' γ) ∈ S.support from ht)
    · simpa only [x, one_mul] using
        (show (fun γ => H γ + H' γ + χ γ) ∈ S.support from S.support.add_mem ht hs)
  have xc : IsCharacter x := by
    intro γ δ
    have hh := hT γ δ
    simp only [Pi.add_apply] at hh
    simp only [x, hh, hχ γ δ]
    ring
  have xi : S.ZeroInert x := by
    intro τ F h
    obtain ⟨h0,h1,h2⟩ := hl.inert τ F h
    simp only [x, h0, h1, h2, Bit.twice, mul_zero, add_zero]
  have xr : S.Homogeneous x := by
    intro τ F h
    obtain ⟨hf, B, h₁, h₂⟩ := hl.large τ F h
    simp only [x, h₁, h₂, hf]
    calc
      _ = S.r τ F * (H τ + H' τ + a * χ τ) + (B * χ τ + B * χ τ) := by ring
      _ = _ := by rw [Bit.twice, add_zero]
  have xb : S.Constant x b := by
    intro τ F h
    simp only [x, graph τ F h]
    rw [add_comm _ b, add_assoc, Bit.twice, add_zero]
  obtain ⟨c,he⟩ := hc.constant_on_toggles xs xc xi xr xb
  have constant (τ F) (h : (τ,F) ∈ S.toggled) : H τ = b + c := by
    obtain ⟨zτ,zF,h₁,h₂⟩ := hl.toggle τ F h
    obtain ⟨eτ,eF⟩ := he τ F h
    simp only [x, zτ, zF, h₁, h₂, mul_zero, add_zero] at eτ eF
    have eq : H' τ = c := by
      apply add_left_cancel (a := S.r τ F * (H τ + H' τ))
      exact (show _ = S.r τ F * H τ + (S.r τ F + 1) * H' τ by ring).trans eF
    rw [← eτ, eq, add_assoc, Bit.twice, add_zero]
  obtain ⟨τ₀,F₀,h₀,t₀⟩ := hl.colors 0
  obtain ⟨τ₁,F₁,h₁,t₁⟩ := hl.colors 1
  exact zero_ne_one (t₀.symm.trans ((constant _ _ h₀).trans ((constant _ _ h₁).symm.trans t₁)))

/-- An affine spanning certificate in the binary plane consists of three
distinct values, giving two distinct nonzero differences. -/
def Spans (S : Sites Γ) (bits : Γ → Bit × Bit) : Prop :=
  ∃ x ∈ S.large, ∃ y ∈ S.large, ∃ z ∈ S.large,
    bits x.1 ≠ bits y.1 ∧ bits x.1 ≠ bits z.1 ∧ bits y.1 ≠ bits z.1

theorem LocalPair.spans {χ H H' : Γ → Bit} (hl : S.LocalPair χ H H')
    (hc : S.EdgeControl) (hs : χ ∈ S.support) (ht : H+H' ∈ S.support)
    (hχ : IsCharacter χ) (hT : IsCharacter (H+H'))
    (old : ∀ b : Bit, ∃ x ∈ S.large, χ x.1 = b) :
    S.Spans (fun γ => (χ γ, H γ + H' γ)) := by
  obtain ⟨x, hx, ex⟩ := old 0
  obtain ⟨y, hy, ey⟩ := old 1
  let T := H + H'
  let a := T y.1 + T x.1
  have h := hl.no_graph hc hs ht hχ hT a (T x.1)
  push Not at h
  obtain ⟨τ,F,hz,he⟩ := h
  refine ⟨x,hx,y,hy,(τ,F),hz,?_,?_,?_⟩
  · intro hn
    exact zero_ne_one (ex.symm.trans ((congrArg Prod.fst hn).trans ey))
  · intro hn
    have e₁ : χ τ = 0 := (congrArg Prod.fst hn.symm).trans ex
    have e₂ : H τ + H' τ = T x.1 := congrArg Prod.snd hn.symm
    exact he (by rw [e₁, mul_zero, zero_add, e₂])
  · intro hn
    have e₁ : χ τ = 1 := (congrArg Prod.fst hn.symm).trans ey
    have e₂ : H τ + H' τ = T y.1 := congrArg Prod.snd hn.symm
    apply he
    rw [e₁, mul_one, e₂]
    unfold a
    rw [add_assoc, Bit.twice, add_zero]

end Sites


variable {K : Type*} [Field K] [CharZero K] {O : Subring K} {ρ : O →+* ZMod 2}
  {G : Type*} [Fintype G] {hρ : Residue ρ} {u : K}

omit [CharZero K] in
theorem Horizontal.augmentation {σ : PermAction Γ G} {η : Γ → O}
    {p : Γ → Row ρ G} (hp : Horizontal σ η p) :
    IsCharacter (fun γ => (p γ).χ) := by
  intro γ δ
  have he (i : G) : (p (γ*δ)).f i = (p γ).f i + (p δ).f (σ γ i) :=
    hp.f_cocycle γ δ i
  simp only [Row.χ, he, Finset.sum_add_distrib, Equiv.sum_comp (σ γ) (p δ).f]

/-- Assumptions on the two matched draws needed after the vertical step.
In particular the sum of the two second coordinates is only required to
have the right support. Its character property is proved from (S4). -/
structure Retained (S : Sites Γ) (m : Γ → Matched hρ G) : Prop where
  regular : ∃ σ η, Nonempty (Horizontal σ η (fun γ => (m γ).first))
  second : ∃ κ, Horizontal.Second κ (fun γ => (m γ).first) ∧
    Horizontal.Second κ (fun γ => (m γ).second)
  f_support : (fun γ => (m γ).first.χ) ∈ S.support
  H_support : (fun γ => (m γ).first.H + (m γ).second.H) ∈ S.support
  old : ∀ b : Bit, ∃ p ∈ S.large, (m p.1).first.χ = b
  rows : S.LocalPair (fun γ => (m γ).first.χ)
    (fun γ => (m γ).first.H) (fun γ => (m γ).second.H)

theorem Retained.spans {S : Sites Γ} {m : Γ → Matched hρ G} (h : Retained S m)
    (hc : S.EdgeControl) : S.Spans (fun γ => (m γ).bits) := by
  obtain ⟨_,_,⟨hp⟩⟩ := h.regular
  obtain ⟨_,hf,hs⟩ := h.second
  exact h.rows.spans hc h.f_support h.H_support hp.augmentation
    (sum_character hf hs (fun γ => (m γ).f)) h.old

private theorem sum_ne_zero {a b : Bit × Bit} (h : a ≠ b) : a+b ≠ 0 := by
  intro he
  have hb : b+b = 0 := Prod.ext (Bit.twice _) (Bit.twice _)
  exact h (add_right_cancel (he.trans hb.symm))

/-- The arithmetic frequency input here only has to transfer labels already
present on the retained large list to each of four prescribed windows.
The conclusion includes the dual-lattice assertion and (P2) at the
chosen positions. -/
theorem separated_square {S : Sites Γ} {m : Γ → Matched hρ G} (h : Retained S m)
    (hc : S.EdgeControl) (hu : Ramified O u) (windows : Fin 4 → Set Γ)
    (freq : ∀ i, ∀ p ∈ S.large, ∃ γ ∈ windows i, (m γ).bits = (m p.1).bits) :
    ∃ γ : Fin 4 → Γ, (∀ i, γ i ∈ windows i) ∧
    let x := fun i => (m (γ i)).square
    (∀ i, x i ∈ regularLattice O G ∧
      ∀ y ∈ regularLattice O G, sumWeil y (regularC u (x i)) ∈ O) ∧
    ∃ z : O, (z : K) = sumWeil (x 0 + x 1) (regularC u (x 2 + x 3)) +
      sumWeil (regularC u (x 0 + x 1)) (x 2 + x 3) ∧ ρ z = 1 := by
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := h.spans hc
  let t : Fin 4 → Γ × Γ := ![x,y,x,z]
  have ht (i : Fin 4) : t i ∈ S.large := by
    fin_cases i
    · exact hx
    · exact hy
    · exact hx
    · exact hz
  choose γ hg he using fun i => freq i (t i) (ht i)
  refine ⟨γ,hg,four_corner_test hu (fun i => m (γ i)) ?_ ?_ ?_⟩
  · rw [he, he]
    exact sum_ne_zero hxy
  · rw [he, he]
    exact sum_ne_zero hxz
  · rw [he, he, he, he]
    exact fun e => hyz (add_left_cancel e)

end Nilsson.Goldfeld
end

