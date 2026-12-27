import Scale.Counts

/-! A rank that is a descent along an entire chain freezes the center
    of every coordinate. -/

namespace Scale
variable {k L i : ℕ} {x y : Point k}

def lowBit (L i : ℕ) (x : Point k) (j : Fin k) : Bool :=
  decide (fold (L*(k+1)) (x j) ≤ L*i)

def anchor (L i : ℕ) (x : Point k) (j : Fin k) :=
  center (L*(k+1)) (lowBit L i x j) (x j)

theorem lowBit_eq (hL : 0 < L)
    (hx : Descent (bits L x) i) (hy : Descent (bits L y) i)
    (hxy : rho x y ≤ L) (j : Fin k) :
    lowBit L i x j = lowBit L i y j := by
  have ht : 0 < L*(k+1) := Nat.mul_pos hL (Nat.succ_pos k)
  have a := descent_bands hx j
  have b := descent_bands hy j
  have c := fold_bound ht (x j) (y j)
  have d := fold_bound ht (y j) (x j)
  have := rho_le (x:=x) (y:=y) j
  unfold lowBit
  congr 1
  apply propext
  omega

theorem anchor_near (hL : 0 < L) (hx : Descent (bits L x) i) (j : Fin k) :
    (x j - anchor L i x j).natAbs + L ≤ L*(k+1) := by
  have h := descent_bands hx j
  have hik := Nat.mul_le_mul_left L (descent_le hx)
  obtain ⟨_,u,v⟩ := fold_info (T:=L*(k+1)) (Nat.mul_pos hL (Nat.succ_pos k)) (x j)
  have hkk : L*(k+1) = L*k+L := Nat.mul_succ _ _
  unfold anchor lowBit
  by_cases he : fold (L*(k+1)) (x j) ≤ L*i
  · rw [decide_eq_true he]
    omega
  rw [decide_eq_false he]
  omega

theorem anchor_eq (hL : 0 < L)
    (hx : Descent (bits L x) i) (hy : Descent (bits L y) i)
    (hxy : rho x y ≤ L) : anchor L i x = anchor L i y := by
  funext j
  have ax := anchor_near hL hx j
  have ay := anchor_near hL hy j
  unfold anchor at ax ay ⊢
  rw [lowBit_eq hL hx hy hxy j] at ax ⊢
  exact same_center ((rho_le j).trans hxy) ax ay hL

def Admissible (k : ℕ) (b : ℕ → Bool) : Prop :=
  b 0 = true ∧ ∀ i, k < i → b i = false

theorem admissible_bits (L : ℕ) (x : Point k) : Admissible k (bits L x) :=
  ⟨bits_zero _ _, fun _ h ↦ bits_false _ _ h⟩

def diameter (k L : ℕ) := 2*(L*(k+1))*k
def period (k L : ℕ) := 2*(L*(k+1))

theorem by_descent {C : Type} [Fintype C] {q : ℕ} (hL : 0 < L)
    (hq : Fintype.card C ≤ q)
    (color : (ℕ → Bool) → C) (rank : (ℕ → Bool) → ℕ)
    (hgood : ∀ b, Admissible k b → Descent b (rank b))
    (huniq : ∀ b b', Admissible k b → Admissible k b' →
      (∀ s, difference s b b' ≤ L) → color b = color b' → rank b = rank b') :
    Periodic k L q (diameter k L) (period k L) := by
  let e : C ↪ Fin q := (Fintype.equivFin C).toEmbedding.trans (Fin.castLEEmb hq)
  let f (z : Point k) := e (color (bits L z))
  let r (z : Point k) := rank (bits L z)
  have good (z : Point k) : Descent (bits L z) (r z) :=
    hgood _ (admissible_bits _ _)
  have same (u v : Point k) (h : Chain L f u v) :
      anchor L (r u) u = anchor L (r v) v := by
    induction h with
    | refl => rfl
    | @tail a b _ hab ih =>
      have hr : r a = r b := huniq _ _ (admissible_bits _ _) (admissible_bits _ _)
        (fun s ↦ (diff_bound hL a b s).trans hab.2) (e.injective hab.1)
      exact ih.trans (by
        rw [hr]
        exact anchor_eq hL (hr ▸ good a) (good b) hab.2)
  refine ⟨f,?_,?_⟩
  · intro u v h
    apply rho_uniform
    intro j
    have a := anchor_near hL (good u) j
    have b := anchor_near hL (good v) j
    have := congrFun (same u v h) j
    omega
  intro u z
  unfold f period
  rw [bits_period]

end Scale
