module

public import Nilsson.Geometric

/-! Simultaneous tests (real.tex, joint). Pairwise products suffice, with
binomial coefficients incorporated in the cycle at each step. -/
@[expose] public section
noncomputable section
namespace Nilsson.Tests

structure Space (K : Type*) [Field K] where
  R : Type
  [ring : CommRing R]
  ρ : K →+* R
  N : ℕ
  d : ℕ
  L : R
  u : R
  cycles : AddSubgroup R
  amplePower : L^d ∈ cycles
  rational : ∀ q : ℚ, ρ (q:K) * L^d ∈ cycles

attribute [local instance] Space.ring
variable {K A I : Type*} [Field K] [CommRing A] [Algebra ℚ A]

def Ready (X : Space K) : Prop :=
  X.d < X.N ∧ X.N < 2 * X.d ∧ X.u ≠ 0 ∧ X.L^(X.d+1)*X.u = 0

def HasTest (X : Space K) (y : K) : Prop :=
  ∃ C ∈ X.cycles, C * X.u = X.ρ y * (X.L^X.d * X.u)

theorem one (X : Space K) : HasTest X 1 :=
  ⟨_, X.amplePower, by rw [map_one, one_mul]⟩

theorem rat (X : Space K) (q : ℚ) : HasTest X (q:K) :=
  ⟨_, X.rational q, mul_assoc _ _ _⟩

theorem add {X : Space K} {y z : K} (hy : HasTest X y) (hz : HasTest X z) :
    HasTest X (y+z) := by
  obtain ⟨C,hC,e⟩ := hy
  obtain ⟨D,hD,f⟩ := hz
  exact ⟨C+D, X.cycles.add_mem hC hD, by rw [add_mul,e,f,map_add,add_mul]⟩

structure Product (X Y Z : Space K) where
  p : X.R →+* Z.R
  q : Y.R →+* Z.R
  sc₁ : ∀ c, p (X.ρ c) = Z.ρ c
  sc₂ : ∀ c, q (Y.ρ c) = Z.ρ c
  polarization : Z.L = p X.L + q Y.L
  vector : Z.u = p X.u * q Y.u
  dim : Z.N = X.N + Y.N
  degree : Z.d = X.d + Y.d
  kun : X.u ≠ 0 → Y.u ≠ 0 → p X.u * q Y.u ≠ 0
  exterior : ∀ C ∈ X.cycles, ∀ D ∈ Y.cycles, p C * q D ∈ Z.cycles

namespace Product
variable {X Y Z : Space K} (M : Product X Y Z)
include M

theorem kills (h : Ready X) (g : Ready Y) :
    M.p X.L ^ (X.d+1) * Z.u = 0 ∧ M.q Y.L ^ (Y.d+1) * Z.u = 0 := by
  rw [M.vector]
  constructor
  · rw [← mul_assoc, ← map_pow, ← map_mul, h.2.2.2, map_zero, zero_mul]
  · rw [mul_left_comm, ← map_pow, ← map_mul, g.2.2.2, map_zero, mul_zero]

theorem ready (h : Ready X) (g : Ready Y) : Ready Z := by
  have hh := M.kills h g
  unfold Ready at *
  rw [M.dim, M.degree, M.polarization]
  exact ⟨by omega, by omega, M.vector.trans_ne (M.kun h.2.2.1 g.2.2.1),
    Hodge.power_beyond _ _ _ _ _ hh.1 hh.2⟩

theorem mul (h : Ready X) (g : Ready Y) {y z : K} (hy : HasTest X y) (hz : HasTest Y z) :
    HasTest Z (y*z) := by
  obtain ⟨C,hC,e⟩ := hy
  obtain ⟨D,hD,f⟩ := hz
  have hh := M.kills h g
  refine ⟨_, Z.cycles.nsmul_mem (M.exterior C hC D hD) ((X.d+Y.d).choose X.d), ?_⟩
  rw [M.degree, M.polarization, Hodge.power_top _ _ _ _ _ hh.1 hh.2,
    smul_mul_assoc, mul_smul_comm]
  congr 1
  rw [M.vector, mul_mul_mul_comm (M.p C), ← map_mul, ← map_mul, e, f, map_mul, map_mul M.q,
    M.sc₁, M.sc₂, map_mul Z.ρ, map_mul M.p, map_mul M.q, map_pow, map_pow]
  ring

end Product

/-- A collection of geometric tests closed under binary products. -/
structure System (K : Type*) [Field K] where
  obj : Space K → Prop
  start : ∃ X, obj X ∧ Ready X
  product : ∀ X Y, obj X → obj Y → Ready X → Ready Y →
    ∃ Z, obj Z ∧ Nonempty (Product X Y Z)

variable (G : System K) (f : A →+* K) (s : Set A)
    (gens : ∀ a ∈ s, ∃ X, G.obj X ∧ Ready X ∧ HasTest X (f a))
    (hgen : Algebra.adjoin ℚ s = ⊤)
include gens hgen

theorem single (a : A) : ∃ X, G.obj X ∧ Ready X ∧ HasTest X (f a) := by
  have ha : a ∈ Algebra.adjoin ℚ s := by rw [hgen]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem a h => exact gens a h
  | algebraMap q =>
    obtain ⟨X,h,r⟩ := G.start
    have he := map_ratCast (f.comp (algebraMap ℚ A)) q
    simp only [Rat.cast_id, RingHom.comp_apply] at he
    rw [he]
    exact ⟨X,h,r,rat X q⟩
  | add a b _ _ h g =>
    obtain ⟨X,hX,rX,ha⟩ := h
    obtain ⟨Y,hY,rY,hb⟩ := g
    obtain ⟨Z,hZ,⟨M⟩⟩ := G.product X Y hX hY rX rY
    refine ⟨Z,hZ,M.ready rX rY,?_⟩
    rw [map_add]
    exact add (by simpa using M.mul rX rY ha (one Y)) (by simpa using M.mul rX rY (one X) hb)
  | mul a b _ _ h g =>
    obtain ⟨X,hX,rX,ha⟩ := h
    obtain ⟨Y,hY,rY,hb⟩ := g
    obtain ⟨Z,hZ,⟨M⟩⟩ := G.product X Y hX hY rX rY
    exact ⟨Z,hZ,M.ready rX rY,by rw [map_mul]; exact M.mul rX rY ha hb⟩

theorem joint [Fintype I] (y : I → A) :
    ∃ X, G.obj X ∧ Ready X ∧ ∀ i, HasTest X (f (y i)) := by
  classical
  suffices ∀ t : Finset I, ∃ X, G.obj X ∧ Ready X ∧ ∀ i ∈ t, HasTest X (f (y i)) by
    simpa using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using G.start
  | @insert i t _ ih =>
    obtain ⟨X,hX,rX,hi⟩ := single G f s gens hgen (y i)
    obtain ⟨Y,hY,rY,hy⟩ := ih
    obtain ⟨Z,hZ,⟨M⟩⟩ := G.product X Y hX hY rX rY
    refine ⟨Z,hZ,M.ready rX rY,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simpa using M.mul rX rY hi (one Y)
    · simpa using M.mul rX rY (one X) (hy j hj)

/-- The projective-line construction is needed only for a list already
realized on a single space. No simultaneous test assumption on A is required. -/
theorem character [CharZero K] (hf : Function.Injective f) (roots : ∀ r : K, ∃ t, t*t = r)
    (build : ∀ (n : ℕ), 0 < n → ∀ (X : Space K), G.obj X → Ready X →
      ∀ y : Fin n → K, (∀ j, HasTest X (y j)) → Nonempty (Proper.RealizedJoint y))
    (cases : ∀ x ∈ s, ∃ a b : ℚ, 0 < b ∧
      Nonempty (Exchange.BoundCase (f (algebraMap ℚ A a + algebraMap ℚ A b * x)) (Set.range f)) ∧
      Nonempty (Exchange.BoundCase (f (algebraMap ℚ A a - algebraMap ℚ A b * x)) (Set.range f))) :
    Nonempty (A →+* ℝ) := by
  refine Exchange.real_character_from_bundles f hf roots ?_ s hgen cases
  intro n hn y
  obtain ⟨X,hX,hR,hy⟩ := joint G f s gens hgen y
  exact build n hn X hX hR _ hy

end Nilsson.Tests
