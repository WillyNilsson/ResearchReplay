import Contour.Strips

/-!
# Sorting switches

The same ordered word represents a given switch word in every quotient
where the relevant switches commute. This uniformity permits choosing
a scale in a finite prefix before specifying its infinite tail.
-/

noncomputable section
open Classical

namespace Contour
variable {G : Type} [Group G] (T W : G)

@[simp] theorem sw_pow (i : ℤ) (k : ℕ) :
    (sw T W i)^k = T^i * W^k * T^(-i) := by
  simp only [sw,zpow_neg,conj_pow]

theorem sw_four (h4 : W^4 = 1) (i : ℤ) : (sw T W i)^4 = 1 := by
  simp [h4]

def atMost (b : ℕ) (w : List ℤ) := ∀ i ∈ w, i.natAbs ≤ b

def eval (w : List ℤ) : G := (w.map (sw T W)).prod

@[simp] theorem eval_cons (i : ℤ) (w : List ℤ) :
    eval T W (i::w) = sw T W i * eval T W w := by simp [eval]

@[simp] theorem eval_nil : eval T W [] = 1 := by simp [eval]

@[simp] theorem eval_append (u v : List ℤ) :
    eval T W (u ++ v) = eval T W u * eval T W v := by simp [eval]

theorem eval_cost {b : ℕ} {w : List ℤ} (h : atMost b w) :
    eval T W w ∈ ball T W (w.length * (2*b+1)) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [eval_cons, List.length_cons, Nat.succ_mul, add_comm]
    have hi := h _ (List.mem_cons_self ..)
    have ht : sw T W i ∈ ball T W (2*b+1) := by
      exact enlarge (by omega) (mem_product
        (mem_product (mem_shift T W i) (show W ∈ ball T W 1 by simp))
        (mem_shift T W (-i)))
    exact mem_product ht (ih fun j hj ↦ h j (List.mem_cons_of_mem _ hj))

theorem window_word {x : G} {b : ℕ} (h4 : W^4 = 1) (hx : x ∈ window T W b) :
    ∃ w, atMost b w ∧ eval T W w = x := by
  let R (y : G) := ∃ w, atMost b w ∧ eval T W w = y
  have mul {y z : G} (hy : R y) (hz : R z) : R (y*z) := by
    obtain ⟨u,hu,rfl⟩ := hy
    obtain ⟨v,hv,rfl⟩ := hz
    refine ⟨u++v,fun i hi ↦ ?_, eval_append ..⟩
    exact (List.mem_append.mp hi).elim (hu i) (hv i)
  have aux : R x ∧ R x⁻¹ := by
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨i,hi,rfl⟩ := hy
      refine ⟨⟨[i],by simpa [atMost], by simp⟩,
        ⟨[i,i,i],by simpa [atMost], ?_⟩⟩
      apply eq_inv_of_mul_eq_one_left
      simpa only [eval_cons,eval_nil,mul_one,mul_assoc,pow_succ,pow_zero,one_mul]
        using sw_four T W h4 i
    | one =>
      have ho : R 1 := ⟨[],by simp [atMost],eval_nil ..⟩
      exact ⟨ho,by simpa using ho⟩
    | mul y z _ _ hy hz =>
      exact ⟨mul hy.1 hz.1, by rw [mul_inv_rev]; exact mul hz.2 hy.2⟩
    | inv y _ hy => exact ⟨hy.2, by simpa using hy.1⟩
  exact aux.1

/-- Sorted product over [lo, lo + m). -/
def scan (lo : ℤ) (m : ℕ) (e : ℤ → ℕ) : G :=
  match m with
  | 0 => 1
  | k+1 => (sw T W lo)^(e lo) * scan (lo+1) k e

theorem scan_succ (lo : ℤ) (m : ℕ) (e : ℤ → ℕ) :
    scan T W lo (m+1) e = (sw T W lo)^(e lo) * scan T W (lo+1) m e := rfl

theorem scan_zero (lo : ℤ) (m : ℕ) : scan T W lo m (fun _ ↦ 0) = 1 := by
  induction m generalizing lo with
  | zero => rfl
  | succ m ih => rw [scan, pow_zero, one_mul, ih]

theorem scan_window {lo : ℤ} {m b : ℕ} (e : ℤ → ℕ)
    (h : ∀ i : ℤ, lo ≤ i → i < lo+m → i.natAbs ≤ b) :
    scan T W lo m e ∈ window T W b := by
  induction m generalizing lo with
  | zero => rw [scan]; exact (window ..).one_mem
  | succ m ih =>
    rw [scan]
    exact (window ..).mul_mem
      ((window ..).pow_mem (sw_mem _ _ (h lo le_rfl (by omega))) _)
      (ih fun i hi hi' ↦ h i (by omega) (by omega))

theorem scan_core (lo : ℤ) (m : ℕ) {e : ℤ → ℕ} {s : ℕ} (he : ∀ i, e i ≤ s) :
    T^(-lo) * scan T W lo (m+1) e * T^(lo+m) ∈ ball T W (s*(m+1)+m) := by
  induction m generalizing lo with
  | zero =>
    simp [scan,mul_assoc]
    exact enlarge (he lo) (mem_switch ..)
  | succ m ih =>
    have eq : T^(-lo) * scan T W lo (m+1+1) e * T^(lo+(m+1:ℕ)) =
        W^(e lo) * T * (T^(-(lo+1)) * scan T W (lo+1) (m+1) e * T^(lo+1+m)) := by
      rw [scan, sw_pow, Nat.cast_add, Nat.cast_one]
      group
    rw [eq]
    refine enlarge ?_ (mem_product (mem_product (mem_switch T W (e lo))
      (show T ∈ ball T W 1 by simp)) (ih (lo+1)))
    rw [Nat.mul_succ s (m+1)]
    have := he lo
    omega

theorem scan_cost (lo : ℤ) (m : ℕ) {e : ℤ → ℕ} {s : ℕ} (he : ∀ i, e i ≤ s) :
    scan T W lo (m+1) e ∈
      ball T W (lo.natAbs + (s*(m+1)+m) + (-(lo+m)).natAbs) := by
  have h := mem_product (mem_product (mem_shift T W lo)
    (scan_core T W lo m he)) (mem_shift T W (-(lo+m)))
  rw [← mul_assoc,← mul_assoc,zpow_neg,mul_inv_cancel,one_mul,
    mul_assoc,zpow_neg,mul_inv_cancel,mul_one] at h
  exact h

def sorted (b : ℕ) (e : ℤ → ℕ) := scan T W (-b) (2*b+1) e

theorem sorted_cost (b : ℕ) {e : ℤ → ℕ} (he : ∀ i, e i ≤ 3) :
    sorted T W b e ∈ ball T W (10*b+3) :=
  enlarge (by omega) (scan_cost T W (-b) (2*b) he)

def commuteIn (b : ℕ) : Prop :=
  ∀ i j : ℤ, i.natAbs ≤ b → j.natAbs ≤ b → Commute (sw T W i) (sw T W j)

private def tick (e : ℤ → ℕ) (i j : ℤ) := if j = i then (e i+1)%4 else e j

private theorem scan_untouched {i lo : ℤ} (m : ℕ) (e : ℤ → ℕ) (hi : i < lo) :
    scan T W lo m (tick e i) = scan T W lo m e := by
  induction m generalizing lo with
  | zero => rfl
  | succ m ih =>
    have : tick e i lo = e lo := if_neg hi.ne'
    rw [scan_succ, scan_succ T W lo m e, this, ih (by omega)]

private theorem pow_tick {g : G} (h4 : g^4 = 1) (s : ℕ) :
    g^((s+1)%4) = g * g^s := by
  calc
    _ = g^((s+1)%4 + 4*((s+1)/4)) := by rw [pow_add,pow_mul,h4,one_pow,mul_one]
    _ = _ := by rw [Nat.mod_add_div, pow_succ']

private theorem scan_tick (e : ℤ → ℕ) {lo i : ℤ} {m b : ℕ}
    (h4 : W^4 = 1) (hc : commuteIn T W b)
    (hb : ∀ j : ℤ, lo ≤ j → j < lo+m → j.natAbs ≤ b)
    (hl : lo ≤ i) (hu : i < lo+m) :
    scan T W lo m (tick e i) = sw T W i * scan T W lo m e := by
  induction m generalizing lo with
  | zero => omega
  | succ m ih =>
    rw [scan_succ, scan_succ T W lo m e]
    by_cases h : lo = i
    · subst lo
      have hh : tick e i i = (e i+1)%4 := if_pos rfl
      rw [hh,pow_tick (sw_four T W h4 i),scan_untouched T W m e (by omega),mul_assoc]
    · have hh : tick e i lo = e lo := if_neg h
      rw [hh, ih (fun j hj hj' ↦ hb j (by omega) (by omega)) (by omega) (by omega)]
      exact ((hc i lo (hb i hl hu) (hb lo le_rfl (by omega))).pow_right _).left_comm _ |>.symm

/-- The order of switches can be fixed independently of the quotient. -/
def normalForm (b : ℕ) (w : List ℤ) (e : ℤ → ℕ) : Prop :=
  ∀ {H : Type} [Group H] (A B : H), B^4 = 1 → commuteIn A B b →
    eval A B w = sorted A B b e

theorem order_word {b : ℕ} {w : List ℤ} (h : atMost b w) :
    ∃ e, (∀ i, e i ≤ 3) ∧ normalForm b w e := by
  induction w with
  | nil =>
    refine ⟨fun _ ↦ 0, fun _ ↦ Nat.zero_le _, ?_⟩
    intro H inst A B _ _
    exact (scan_zero ..).symm
  | cons i w ih =>
    have hi := h i (List.mem_cons_self ..)
    obtain ⟨e,he,hn⟩ := ih (fun j hj ↦ h j (List.mem_cons_of_mem _ hj))
    refine ⟨tick e i, ?_, ?_⟩
    · intro j
      dsimp [tick]
      split
      · omega
      exact he j
    intro H inst A B h4 hc
    rw [eval_cons,hn A B h4 hc]
    exact (scan_tick A B e h4 hc (fun j _ _ ↦ by omega) (by omega) (by omega)).symm

variable {H : Type} [Group H] (f : G →* H)

@[simp] theorem map_sw (i : ℤ) : f (sw T W i) = sw (f T) (f W) i := by
  simp [sw]

@[simp] theorem map_eval (w : List ℤ) : f (eval T W w) = eval (f T) (f W) w := by
  induction w with
  | nil => simp
  | cons i w ih => rw [eval_cons, map_mul, map_sw, ih, eval_cons]

@[simp] theorem map_scan (lo : ℤ) (m : ℕ) (e : ℤ → ℕ) :
    f (scan T W lo m e) = scan (f T) (f W) lo m e := by
  induction m generalizing lo with
  | zero => simp [scan]
  | succ m ih => rw [scan, map_mul, map_pow, map_sw, ih, scan]

@[simp] theorem map_sorted (b : ℕ) (e : ℤ → ℕ) :
    f (sorted T W b e) = sorted (f T) (f W) b e := map_scan ..

end Contour
