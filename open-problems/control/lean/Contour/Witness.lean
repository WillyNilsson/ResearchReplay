import Contour.Device

/-!
# Many short generators in one finite subgroup

The word for p writes the n remote bits, applies the square of the main
switch and undoes the writing. On a distinguished fiber of the nth
level the action is exactly the triangular involution with label p.
-/

noncomputable section
open Classical

namespace Contour
open Device Lamps

variable {G : Type} [Group G] {n M : ℕ}

private def record (p : Word n) (i : ℤ) : ℕ :=
  if ∃ j : Fin n, i = (n : ℤ)+j.val ∧ p j = true then 1 else 0

def route (A B : G) (p : Word n) := scan A B n n (record p)
def key (A B : G) (p : Word n) := (route A B p)⁻¹ * B^2 * route A B p

theorem route_cost (A B : G) (p : Word n) (hn : 0 < n) :
    route A B p ∈ ball A B (5*n-2) := by
  have he (i : ℤ) : record p i ≤ 1 := by unfold record; split <;> decide
  unfold route
  have h := scan_cost A B (n : ℤ) (n-1) he
  rw [Nat.sub_add_cancel hn] at h
  exact enlarge (by omega) h

theorem key_cost (A B : G) (p : Word n) (hn : 0 < n) :
    key A B p ∈ ball A B (10*n) := by
  have h := route_cost A B p hn
  exact enlarge (by omega) (mem_product (mem_product (mem_inverse h) (mem_switch _ _ 2)) h)

theorem key_mem (A B : G) (p : Word n) :
    key A B p ∈ window A B (2*n) := by
  have h : route A B p ∈ window A B (2*n) :=
    scan_window A B _ (fun i _ _ ↦ by omega)
  have he : B ∈ window A B (2*n) := by
    simpa [sw] using sw_mem A B (b := 2*n) (i := 0) (by simp)
  exact (window ..).mul_mem
    ((window ..).mul_mem ((window ..).inv_mem h) ((window ..).pow_mem he _)) h

theorem key_double (A B : G) (p : Word n) (h : B^4 = 1) :
    key A B p * key A B p = 1 := by
  unfold key
  have h2 : B^2 * B^2 = 1 := by rw [←pow_add]; exact h
  simp only [mul_assoc, mul_inv_cancel_left]
  rw [←mul_assoc (B^2),h2,one_mul,inv_mul_cancel]

@[simp] theorem map_key {H : Type} [Group H] (A B : G) (f : G →* H) (p : Word n) :
    f (key A B p) = key (f A) (f B) p := by
  simp only [key,route,map_mul,map_inv,map_pow,map_scan]

namespace Device

def emptyTape (n : ℕ) : Tape n := fun _ ↦ false
def base (h : Box (Word n) M) : State n M := (0,emptyTape n,h)

private theorem writes (lo : ℤ) (m : ℕ) (p : Word n)
    (hl : (n : ℤ) ≤ lo) (hu : lo+m ≤ 2*(n : ℤ)) :
    ∃ η : Tape n,
      (∀ j : Fin n, η (site j) = true ↔ lo ≤ (n : ℤ)+j.val ∧ (n : ℤ)+j.val < lo+m ∧ p j = true) ∧
      ∀ h : Box (Word n) M, scan (T n M) (W n M) lo m (record p) (base h) = (0,η,h) := by
  induction m generalizing lo with
  | zero =>
    refine ⟨emptyTape n,?_,fun _ ↦ rfl⟩
    intro j
    simp [emptyTape]
    omega
  | succ m ih =>
    obtain ⟨η,hη,hw⟩ := ih (lo+1) (by omega) (by omega)
    let i : Fin n := ⟨(lo-n).toNat, by omega⟩
    have hi : lo = (n : ℤ) + i.val := by simp only [i]; omega
    have hs : (lo : Cursor n) = site i := by rw [hi]; rfl
    by_cases hpi : p i = true
    · have hrec : record p lo = 1 := if_pos ⟨i,hi,hpi⟩
      refine ⟨flip (site i) η,?_,?_⟩
      · intro j
        by_cases he : j = i
        · subst j
          have hz : η (site i) = false := by
            rw [Bool.eq_false_iff]
            intro h
            have := (hη i).mp h
            omega
          simp [hz,hpi]
          omega
        rw [flip_else η (fun h ↦ he (site_injective h)),hη]
        have hh : j.val ≠ i.val := fun h ↦ he (Fin.ext h)
        have h1 : (lo+1 ≤ (n : ℤ)+j.val) ↔ lo ≤ (n : ℤ)+j.val := by omega
        have h2 : ((n : ℤ)+j.val < lo+1+m) ↔ (n : ℤ)+j.val < lo+(m+1 : ℕ) := by omega
        rw [h1,h2]
      intro h
      rw [scan_succ,hrec,pow_one,Equiv.Perm.mul_apply,hw,sw_apply]
      simp only [zero_add,hs,update_else _ (site_nonzero i)]
    · have hrec : record p lo = 0 := by
        apply if_neg
        rintro ⟨j,hj,hpj⟩
        have he : j = i := Fin.ext (by omega)
        exact hpi (he ▸ hpj)
      refine ⟨η,?_,?_⟩
      · intro j
        rw [hη]
        constructor
        · rintro ⟨h1,h2,h3⟩
          exact ⟨by omega,by omega,h3⟩
        rintro ⟨h1,h2,h3⟩
        have hh : j.val ≠ i.val := fun he ↦ hpi ((Fin.ext he : j = i) ▸ h3)
        exact ⟨by omega,by omega,h3⟩
      intro h
      rw [scan_succ,hrec,pow_zero,one_mul,hw]

theorem route_apply (p : Word n) :
    ∃ η : Tape n, remote η = p ∧
      ∀ h : Box (Word n) M, route (T n M) (W n M) p (base h) = (0,η,h) := by
  obtain ⟨η,hη,hw⟩ := writes (M := M) n n p le_rfl (by omega)
  refine ⟨η,?_,hw⟩
  funext j
  apply Bool.eq_iff_iff.mpr
  rw [remote,hη]
  exact ⟨fun h ↦ h.2.2,fun h ↦ ⟨by omega,by omega,h⟩⟩

theorem key_apply (p : Word n) (h : Box (Word n) M) :
    key (T n M) (W n M) p (base h) = base (lamp M p h) := by
  obtain ⟨η,hη,hr⟩ := route_apply (M := M) p
  let V := route (T n M) (W n M) p
  change (V⁻¹ * W n M ^ 2 * V) (base h) = _
  apply V.injective
  simp only [Equiv.Perm.mul_apply]
  change V (V.symm _) = _
  rw [Equiv.apply_symm_apply]
  simp only [V,hr,W_double,hη,ite_true]

theorem key_girth (A B : G) (f : G →* Level n M) (ha : f A = T n M) (hb : f B = W n M) :
    Girth (fun p : Word n ↦ key A B p) M := by
  intro w hn hm hw he
  have act (u : List (Word n)) (h : Box (Word n) M) :
      f (u.map (key A B)).prod (base h) = base ((u.map (lamp M)).prod h) := by
    induction u with
    | nil => simp
    | cons p u ih =>
      rw [List.map_cons,List.prod_cons,map_mul,Equiv.Perm.mul_apply,ih,map_key,ha,hb,
        key_apply,List.map_cons,List.prod_cons,Equiv.Perm.mul_apply]
  apply Lamps.girth _ _ w hn hm hw
  apply Equiv.Perm.ext
  intro h
  have heq := act w h
  rw [he,map_one,Equiv.Perm.one_apply] at heq
  exact congrArg (fun x : State n M ↦ x.2.2) heq.symm

end Device
end Contour
