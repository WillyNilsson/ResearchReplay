import Contour.Basic

/-!
# Height strips and finite windows
-/
noncomputable section
open Classical
open scoped Pointwise

namespace Contour
variable {G : Type*} [Group G] (T W : G)

/-- Switch at offset i. -/
def sw (i : ℤ) := T^i * W * T^(-i)

/-- Subgroup made of switches at offsets of absolute value at most b. -/
def window (b : ℕ) : Subgroup G :=
  Subgroup.closure {x | ∃ i : ℤ, i.natAbs ≤ b ∧ x = sw T W i}

theorem sw_mem {b : ℕ} {i : ℤ} (h : i.natAbs ≤ b) : sw T W i ∈ window T W b :=
  Subgroup.subset_closure ⟨i,h,rfl⟩

theorem window_mono {b c : ℕ} (h : b ≤ c) : window T W b ≤ window T W c := by
  refine Subgroup.closure_mono ?_
  rintro x ⟨i,hi,rfl⟩
  exact ⟨i, hi.trans h, rfl⟩

structure Height where
  hom : G →* Multiplicative ℤ
  shift : (hom T).toAdd = 1
  lamp : (hom W).toAdd = 0

def stripe (r : ℕ) (z : ℤ) : Fin 2 := ⟨((z / (r : ℤ)) % 2).toNat, by omega⟩

private theorem close_floor {r : ℕ} {z z' : ℤ} (hr : 0 < r)
    (hd : z' ≤ z + r) : z' / (r : ℤ) ≤ z / (r : ℤ) + 1 := by
  have hr' : 0 < (r : ℤ) := by omega
  have h := Int.ediv_le_ediv hr' hd
  rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hr'.ne'] at h
  exact h

theorem same_floor {r : ℕ} {z z' : ℤ} (hr : 0 < r)
    (hd : (-z + z').natAbs ≤ r) (hc : stripe r z = stripe r z') :
    z / (r : ℤ) = z' / (r : ℤ) := by
  have ha := close_floor (z := z) (z' := z') hr (by omega)
  have hb := close_floor (z := z') (z' := z) hr (by omega)
  have hh := congrArg Fin.val hc
  change ((z / (r : ℤ)) % 2).toNat = ((z' / (r : ℤ)) % 2).toNat at hh
  omega

theorem floor_dist {r : ℕ} {z z' : ℤ} (hr : 0 < r)
    (h : z / (r : ℤ) = z' / (r : ℤ)) : (-z+z').natAbs ≤ r := by
  have hr' : 0 < (r : ℤ) := by omega
  have a := Int.mul_ediv_add_emod z (r : ℤ)
  rw [h] at a
  have b := Int.mul_ediv_add_emod z' (r : ℤ)
  have c := Int.emod_nonneg z hr'.ne'
  have d := Int.emod_nonneg z' hr'.ne'
  have e := Int.emod_lt_of_pos z hr'
  have f := Int.emod_lt_of_pos z' hr'
  omega

namespace Height
variable {T W} (π : Height T W)

def ht (x : G) : ℤ := (π.hom x).toAdd

@[simp] theorem ht_mul (x y : G) : π.ht (x*y) = π.ht x + π.ht y := by
  unfold ht
  rw [map_mul]
  rfl

@[simp] theorem ht_inv (x : G) : π.ht x⁻¹ = -(π.ht x) := by
  unfold ht
  rw [map_inv]
  rfl

@[simp] theorem ht_one : π.ht 1 = 0 := by unfold ht; rw [map_one]; rfl

@[simp] theorem ht_T : π.ht T = 1 := π.shift
@[simp] theorem ht_W : π.ht W = 0 := π.lamp

@[simp] theorem ht_pow (n : ℕ) : π.ht (T^n) = n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

variable {r b : ℕ} {x y : G}

theorem step_bound (h : x ∈ alphabet T W) : (π.ht x).natAbs ≤ 1 := by
  rcases (mem_alphabet _ _).mp h with rfl|rfl|rfl|rfl|rfl <;> simp

theorem bound (h : x ∈ ball T W r) : (π.ht x).natAbs ≤ r := by
  induction r generalizing x with
  | zero =>
    have : x = 1 := by simpa using h
    simp [this]
  | succ r ih =>
    rw [ball_add, ball_one] at h
    obtain ⟨a,ha,c,hc,rfl⟩ := Finset.mem_mul.mp h
    rw [ht_mul]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (ih ha) (π.step_bound hc))

def trim (x : G) : G := x * T^(-π.ht x)

theorem restore (x : G) : π.trim x * T^(π.ht x) = x := by
  simp [trim, mul_assoc]

theorem trim_step (hw : π.trim x ∈ window T W b) (hx : (π.ht x).natAbs ≤ b)
    (hy : y ∈ alphabet T W) : π.trim (x*y) ∈ window T W b := by
  have hs : sw T W (π.ht x) ∈ window T W b := sw_mem T W hx
  rcases (mem_alphabet _ _).mp hy with h|h|h|h|h <;> subst y
  · simpa using hw
  · have eq : π.trim (x*T) = π.trim x := by
      simp only [trim,ht_mul,ht_T]
      group
    exact eq.symm ▸ hw
  · have eq : π.trim (x*T⁻¹) = π.trim x := by
      simp only [trim,ht_mul,ht_inv,ht_T]
      group
    exact eq.symm ▸ hw
  · have eq : π.trim (x*W) = π.trim x * sw T W (π.ht x) := by
      simp [trim,sw,mul_assoc]
    rw [eq]
    exact Subgroup.mul_mem _ hw hs
  · have eq : π.trim (x*W⁻¹) = π.trim x * (sw T W (π.ht x))⁻¹ := by
      simp [trim,sw,mul_assoc]
    rw [eq]
    exact Subgroup.mul_mem _ hw (Subgroup.inv_mem _ hs)

theorem trim_path (hw : π.trim x ∈ window T W b) (hx : (π.ht x).natAbs + r ≤ b)
    (hy : y ∈ ball T W r) : π.trim (x*y) ∈ window T W b := by
  induction r generalizing x y with
  | zero =>
    have : y = 1 := by simpa using hy
    simpa [this] using hw
  | succ r ih =>
    rw [add_comm r, ball_add, ball_one] at hy
    obtain ⟨a,ha,c,hc,rfl⟩ := Finset.mem_mul.mp hy
    rw [←mul_assoc]
    have hax : (π.ht (x*a)).natAbs + r ≤ b := by
      rw [ht_mul]
      have := π.step_bound ha
      have := Int.natAbs_add_le (π.ht x) (π.ht a)
      omega
    exact ih (π.trim_step hw (by omega) ha) hax hc

theorem trim_mem (hy : y ∈ ball T W r) : π.trim y ∈ window T W r := by
  simpa only [one_mul] using π.trim_path (x := 1) (b := r) (by simp [trim]) (by simp) hy

theorem chain_strip (hr : 0 < r)
    (p : Chain T W r (stripe r ∘ π.ht) x y) :
    π.ht x / (r : ℤ) = π.ht y / (r : ℤ) ∧ π.trim (x⁻¹*y) ∈ window T W (2*r) := by
  induction p with
  | refl => exact ⟨rfl,by simp [trim]⟩
  | @tail y z _ h ih =>
    have hd := π.bound h.2
    rw [ht_mul,ht_inv] at hd
    refine ⟨ih.1.trans (same_floor hr hd h.1), ?_⟩
    have hu : (π.ht (x⁻¹*y)).natAbs + r ≤ 2*r := by
      rw [ht_mul,ht_inv]
      have := floor_dist hr ih.1
      omega
    simpa only [mul_assoc, mul_inv_cancel_left] using π.trim_path ih.2 hu h.2

include π
theorem two_colors {s : ℕ} (hr : 0 < r)
    (h : ∀ g ∈ window T W (2*r), g ∈ ball T W s) : Colors T W 2 r (s+r) := by
  refine ⟨stripe r ∘ π.ht,fun x y p ↦ ?_⟩
  obtain ⟨hh,ht⟩ := π.chain_strip hr p
  have hv : (π.ht (x⁻¹*y)).natAbs ≤ r := by
    rw [ht_mul,ht_inv]
    exact floor_dist hr hh
  simpa only [restore] using mem_product (h _ ht) (enlarge hv (mem_shift T W _))

theorem unbounded (hr : 0 < r) (D : ℕ) : ¬Colors T W 1 r D := by
  rintro ⟨c,hc⟩
  have aux (n : ℕ) : Chain T W r c 1 (T^n) := by
    induction n with
    | zero => rw [pow_zero]; exact .refl
    | succ n ih =>
      rw [pow_succ]
      exact Chain.trans ih (Chain.step (Subsingleton.elim _ _) (enlarge hr (by simp)))
  have hb := π.bound (hc _ _ (aux (D+1)))
  simp at hb
  omega

end Height
end Contour
