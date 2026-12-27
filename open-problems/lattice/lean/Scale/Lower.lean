import Scale.Apex
import Scale.Sperner

/-! The quantitative obstruction. Label a vertex by the first upper
coordinate face missed by its component, or by k if none is missed. -/
noncomputable section
namespace Scale
open Classical
variable {k L N D : ℕ}

theorem rho_symm (x y : Point k) : rho x y = rho y x := by
  apply Finset.sum_congr rfl
  intro i _
  omega

namespace Parity
variable (L N : ℕ) (f : Point k → Fin k)

def missed (x : Point k) (s : ℕ) :=
  ∀ i : Fin k, s=i.val → ∀ y, Chain L f x y → y i ≠ N

theorem missed_last (x : Point k) : missed L N f x k :=
  fun i hi ↦ by omega

theorem missed_exists (x : Point k) : ∃ s, missed L N f x s :=
  ⟨k,missed_last L N f x⟩

def number (x : Point k) := Nat.find (missed_exists L N f x)

theorem number_min (x : Point k) {s : ℕ} (h : missed L N f x s) :
    number L N f x ≤ s := Nat.find_min' (missed_exists L N f x) h

theorem number_missed (x : Point k) : missed L N f x (number L N f x) :=
  Nat.find_spec (missed_exists L N f x)

theorem number_le {x y : Point k} (h : Chain L f x y) :
    number L N f y ≤ number L N f x := by
  apply number_min
  intro i hi z hz
  exact number_missed L N f x i hi z (Relation.ReflTransGen.trans h hz)

theorem number_same (x y : Point k) (hc : f x = f y) (hd : rho x y ≤ L) :
    number L N f x = number L N f y :=
  Nat.le_antisymm (number_le L N f (.single ⟨hc.symm, by rwa [rho_symm]⟩))
    (number_le L N f (.single ⟨hc,hd⟩))

theorem number_lower {D : ℕ} (hN : D < N)
    (hD : ∀ x y, Chain L f x y → rho x y ≤ D) (x : Point k) (i : Fin k)
    (hx : x i=0) : number L N f x ≤ i.val := by
  apply number_min
  intro j hj y hy
  have he : i=j := Fin.ext hj
  subst j
  have := (rho_le i).trans (hD x y hy)
  omega

theorem number_upper (x : Point k) (i : Fin k) (hx : x i=N) :
    number L N f x ≠ i.val :=
  fun h ↦ number_missed L N f x i h x .refl hx

end Parity
open Parity

theorem lower_bound (small : 2*k*tail k L < 2^k) (D : ℕ) :
    ¬ Colored k L k D := by
  intro h
  obtain ⟨f,hf⟩ := h
  let N := 2*D+1
  have hN : D<N := by unfold N; omega
  have odd : (N:F) = 1 := by
    have h2 : (2:F)=0 := by decide
    simp [N,h2]
  choose c h₁ h₂ using choose_apex small f (number L N f) (number_same L N f)
  let Z : Data k := ⟨f,number L N f,c,h₁,h₂⟩
  apply Z.obstruction odd
  exact ⟨fun x ↦ number_min L N f x (missed_last L N f x),
    number_lower L N f hN hf, number_upper L N f⟩

end Scale
