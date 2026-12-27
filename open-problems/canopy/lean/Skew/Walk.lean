import Skew.Group

/-!
Symmetric walk on four involutions. The probability of a set after n steps
is defined by the exact recursion for a uniform choice at each step.
-/

namespace Skew
noncomputable section
open Color
open scoped Pointwise

def probability {H : Type} [Group H] (s : Color → H) (A : Set H) : ℕ → H → ℝ
  | 0, g => by classical exact if g ∈ A then 1 else 0
  | n+1, g =>
      (probability s A n (s red * g) + probability s A n (s green * g) +
       probability s A n (s blue * g) + probability s A n (s white * g)) / 4

def ExponentialReturns (H : Type) [Group H] [TopologicalSpace H] : Prop :=
  ∃ (s : Color → H) (U : Set H),
    (∀ c, s c * s c = 1) ∧ IsOpen U ∧ 1 ∈ U ∧
    ∀ n : ℕ, probability s (U ^ n) n 1 ≤ (7/8 : ℝ)^n

private def turn (c : Color) (x : Vertex) : Vertex :=
  if x.height = 0 then ⟨0,step c x.word⟩ else x

private lemma turn_twice (c : Color) (x : Vertex) : turn c (turn c x) = x := by
  rcases x with ⟨i,w⟩
  by_cases h : i = 0
  · subst i
    simp [turn, step_twice]
  · simp [turn,h]

def generator (c : Color) : G := by
  let e : Equiv.Perm Vertex := ⟨turn c,turn c,turn_twice c,turn_twice c⟩
  refine ⟨e,1,?_⟩
  intro x hx
  change turn c x = x
  exact if_neg (by omega)

lemma generator_twice (c : Color) : generator c * generator c = 1 := by
  apply embedding.injective
  exact funext (turn_twice c)

lemma generator_act (c : Color) (w : Word) :
    ev (generator c) ⟨0,w⟩ = ⟨0,step c w⟩ := rfl

def origin : Vertex := ⟨0,root⟩

def U : Set G := {g | ev g origin = origin}

lemma open_U : IsOpen U := by
  have hc : Continuous (fun g : G => ev g origin) :=
    (continuous_apply origin).comp embedding.continuous
  exact (isOpen_discrete {origin}).preimage hc

lemma U_pow (n : ℕ) : U ^ n ⊆ U := by
  induction n with
  | zero =>
    rw [pow_zero]
    intro g hg
    have hg' : g = 1 := hg
    subst g
    rfl
  | succ n ih =>
    rw [pow_succ]
    rintro g hg
    obtain ⟨a,ha,b,hb,rfl⟩ := Set.mem_mul.mp hg
    change ev b origin = origin at hb
    change ev (a*b) origin = origin
    rw [ev_mul, hb]
    exact ih ha

lemma bound (A : Set G) (hA : A ⊆ U) (n : ℕ) (g : G) (w : Word)
    (hg : ev g origin = ⟨0,w⟩) :
    probability generator A n g ≤ (7/8:ℝ)^n * potential w := by
  induction n generalizing g w with
  | zero =>
    classical
    rw [probability, pow_zero, one_mul]
    split
    · rename_i h
      have hh : ev g origin = origin := hA h
      rw [hg] at hh
      have he : w = root := congrArg Vertex.word hh
      simp only [he,potential_root,le_refl]
    · exact potential_nonneg w
  | succ n ih =>
    have h (c : Color) := ih (generator c * g) (step c w)
      (by rw [ev_mul,hg,generator_act])
    rw [probability,pow_succ]
    have hstep := mul_le_mul_of_nonneg_left (potential_step w)
      (show 0 ≤ (7/8:ℝ)^n by positivity)
    linarith only [h red,h green,h blue,h white,hstep]

theorem returns : ExponentialReturns G := by
  refine ⟨generator,U,generator_twice,open_U,rfl,fun n => ?_⟩
  simpa only [potential_root,mul_one] using bound (U^n) (U_pow n) n 1 root rfl

theorem counterexample :
    ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H),
      T2Space H ∧ IsTopologicalGroup H ∧ SkewAmenable H ∧ ExponentialReturns H :=
  ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, skew, returns⟩

end
end Skew
