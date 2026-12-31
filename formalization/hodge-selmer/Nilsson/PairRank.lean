module

public import Nilsson.Partite
public import Nilsson.Select
public import Nilsson.Cross

/-! A density bound for the distinguished pair with the other vectors fixed.
The side length L can be chosen before the control map and all other data. -/

@[expose] public section
noncomputable section
namespace Nilsson.Obstruction
open Matrix
variable {E V J : Type*} [AddCommGroup E] [Module F E] [Fintype E]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype J]

theorem fits_exists (r : ℕ) : ∃ L, Fits (Fin (4*r+1)) L :=
  partite (Bool × Fin (4*r+1))

theorem pair_rank (r L : ℕ) (hl : Fits (Fin (4*r+1)) L)
    (u : J → E) (hu : LinearIndependent F u)
    (c : Form F E →ₗ[F] V) (b : V →ₗ[F] V →ₗ[F] Form F E)
    (hs : ∀ A B, b A B = b B A)
    (hd : ∀ D z w, b (c D) (c D) z w = D z w + D w z)
    (S : E → E → Form F V) (row col : E → Form F V)
    (hS : ∀ z w A B, S z w A B = b A B z w + row z A B + col w A B)
    (K : E → E → Submodule F V)
    (hK : ∀ z w D, (∀ t, D z t = 0) → (∀ t, D w t = 0) →
      (∀ t, D t z = 0) → (∀ t, D t w = 0) →
      (∀ i t, D (u i) t = 0) → (∀ i t, D t (u i) = 0) → c D ∈ K z w)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hsize : (2:ℝ)^(Fintype.card J + (2*L+2)) / Fintype.card E < δ ^ (2^(2*L))) :
    Box.density (fun p : E × E => rk (cut (S p.1 p.2) (K p.1 p.2)) ≤ r) < δ := by
  let I := Fin (4*r+1)
  by_contra! h
  obtain ⟨x,y,X,Y,hi,hall⟩ := Box.independent_box u hu _ L δ hδ h hsize
  obtain ⟨p,q,hpX,hqY,hpY,hqX,hpx,hpy,hqx,hqy,hpu,hqu⟩ := dual_box u x y X Y hi
  obtain ⟨R,U,hT⟩ := select_stable hl (fun a l d e i j =>
    b (c (rankOne (p a) (q l))) (c (rankOne (p d) (q e))) (X i) (Y j))
  let P : E →ₗ[F] Long I := LinearMap.pi fun i => p (R i)
  let Q : E →ₗ[F] Long I := LinearMap.pi fun i => q (U i)
  have hPX (i : Idx I) : P (X (R i)) = Pi.single i 1 := by
    funext j
    change p (R j) (X (R i)) = _
    simp [hpX, Pi.single_apply, eq_comm]
  have hQY (i : Idx I) : Q (Y (U i)) = Pi.single i 1 := by
    funext j
    change q (U j) (Y (U i)) = _
    simp [hqY, Pi.single_apply, eq_comm]
  obtain ⟨T,ts,td,tc,⟨G⟩⟩ := cross_grid x y (fun i => X (R i)) (fun j => Y (U j)) P Q u
    hPX hQY (fun i => funext fun j => hpY _ _) (fun i => funext fun j => hqX _ _)
    (funext fun j => hpx _) (funext fun j => hpy _) (funext fun j => hqx _) (funext fun j => hqy _)
    (fun i => funext fun j => hpu _ _) (fun i => funext fun j => hqu _ _)
    c b hs hd S row col hS K hK
  obtain ⟨v,w,hvw⟩ := high_corner G ts td (hT T tc) r (by simp)
  apply hvw.not_ge
  have hb := hall (place R v) (place U w)
  change rk (cut (S (point x X (place R v)) (point y Y (place U w)))
    (K (point x X (place R v)) (point y Y (place U w)))) ≤ r at hb
  rw [point_place, point_place] at hb
  exact hb

end Nilsson.Obstruction
