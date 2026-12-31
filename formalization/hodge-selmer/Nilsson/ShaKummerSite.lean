module

public import Nilsson.ShaKummerLocal

/-! A selected place with three-cycle Frobenius, unramified
cochains and the diagonal Hilbert symbol input. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase.Local
open Finset
open scoped Classical
attribute [local instance] Local.gg Local.ge Local.me Local.fe
variable {P C : Type*} [Fintype P] [AddCommGroup C] {ι : F →+ C}
  {E k L K Ω : Type*} [Field k] [Field L] [Field K] [Field Ω] [Algebra k L]
  [AddCommGroup E] [Module F E] [Fintype E] {M : Plane E}

theorem fixed_all (J : Local P ι) (I : Set J.Γ) (σ : J.Γ)
    (gen : Subgroup.closure (insert σ I) = ⊤)
    (inertia : ∀ g ∈ I, ∀ t, J.A.ρ g t = t)
    (three : ∀ t, J.A.ρ σ t = t → t = 0)
    (x : J.Γ → J.E) (hx : J.A.Cocycle x) (hI : ∀ g ∈ I, x g = 0) :
    ∃! a, ∀ g, J.A.roots x g a = a := by
  obtain ⟨a,ha,uniq⟩ := J.A.unique_root x σ three
  refine ⟨a,?_,fun t ht => uniq t (ht σ)⟩
  have he : Subgroup.closure (insert σ I) ≤ J.A.stab x hx a := by
    rw [Subgroup.closure_le]
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl|hg
    · exact ha
    change J.A.ρ g a + x g = a
    rw [inertia g hg,hI g hg,add_zero]
  rw [gen] at he
  exact fun g => he (Subgroup.mem_top g)

structure Site (J : Local P ι) (A : Action Gal(L/k) M) (x y : Gal(L/k) → E)
    (γ : Gal(L/k) → F) (p : P) (i : L →+* Ω) (j : K →+* Ω) where
  r : J.Γ →* Gal(L/k)
  π : J.E ≃ₗ[F] E
  field_fixed : ∀ w, i w ∈ Set.range j ↔ ∀ d, r d w = w
  pairing : ∀ a b, J.M.e a b = M.e (π a) (π b)
  linear : ∀ d a, π (J.A.ρ d a) = A.ρ (r d) (π a)
  xres : ∀ d, π (J.x d) = x (r d)
  yres : ∀ d, π (J.y d) = y (r d)
  gres : ∀ d, J.γ d = γ (r d)
  I : Set J.Γ
  σ : J.Γ
  gen : Subgroup.closure (insert σ I) = ⊤
  inertia : ∀ g ∈ I, ∀ a, J.A.ρ g a = a
  zero_x : ∀ g ∈ I, J.x g = 0
  zero_y : ∀ g ∈ I, J.y g = 0
  zero_γ : ∀ g ∈ I, J.γ g = 0
  three : ∀ a, J.A.ρ σ a = a → a = 0
  frob : J.Frobenius I σ
  ψ : P → J.Γ → F
  expand : ∀ u g, J.χ u g = ∑ q, u q * ψ q g
  other : ∀ q, q ≠ p → J.unramifiedChar I (ψ q)
  hilbert : ∀ v, J.unramifiedChar I v → J.localInvariant (ψ p) v = ι (v σ)

namespace Site
variable {J : Local P ι} {A : Action Gal(L/k) M} {x y : Gal(L/k) → E}
  {γ : Gal(L/k) → F} {p : P} {i : L →+* Ω} {j : K →+* Ω}
  (S : J.Site A x y γ p i j)

theorem roots (d : J.Γ) (t : J.E) :
    A.roots x (S.r d) (S.π t) = S.π (J.A.roots J.x d t) := by
  change A.ρ (S.r d) (S.π t) + x (S.r d) = S.π (J.A.ρ d t + J.x d)
  rw [map_add,S.linear,S.xres]

theorem root_test {hn : (-1 : L) ≠ 1} {u : E → L}
    (hu : A.Lift x y γ (Kummer.galois k L hn) u) (ne : ∀ t, u t ≠ 0) :
    ∃ a : J.E, (∀ g, J.A.roots J.x g a = a) ∧
      ∃ α : K, j α = i (u (S.π a) ^ 2) ∧ J.Tested p (squareBit α) := by
  obtain ⟨a,ha,_⟩ := J.fixed_all S.I S.σ S.gen S.inertia S.three J.x J.hx S.zero_x
  obtain ⟨b,hb,_⟩ := J.fixed_all S.I S.σ S.gen S.inertia S.three J.y J.hy S.zero_y
  have hI : J.unramifiedChar S.I (J.rootValue a) := by
    refine ⟨J.A.root_character J.x J.y J.γ J.hy J.hγ a ((J.A.fixed_iff J.x a).mp ha),?_⟩
    intro g hg
    rw [rootValue,Plane.affine,S.zero_γ g hg,S.zero_y g hg,map_zero,zero_add]
  have eig (d : J.Γ) : S.r d (u (S.π a)) = Kummer.sign L (J.rootValue a d) * u (S.π a) := by
    have hg : A.roots x (S.r d) (S.π a) = S.π a := by rw [S.roots,ha]
    rw [rootValue,Plane.affine,S.gres,S.pairing,S.yres]
    exact hu.at_fixed (S.r d) (S.π a) hg
  obtain ⟨α,hα,hσ⟩ := J.square_test S.I S.σ S.frob (J.rootValue a) hI i j S.r S.field_fixed
    hn (u (S.π a)) (ne _) eig
  exact ⟨a,ha,α,hα,S.I,S.σ,S.ψ,a,b,S.frob,ha,hb,hI.2,hσ,S.expand,S.other,S.hilbert⟩

end Site
end Nilsson.ShaBase.Local
end
