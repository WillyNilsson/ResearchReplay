import Tubes.Region
/-! Proper colorings of the annular layers and the count per color. -/
namespace Tubes

def Layer (x y z : Row) : Prop :=
  square x.a x.b y.b y.a z.a ∧
  square x.b x.c y.c y.b z.b ∧
  square x.c x.d y.d y.c z.c ∧
  square x.d x.e y.e y.d z.d ∧
  square x.e x.f y.f y.e z.e ∧
  square x.f x.a y.a y.f z.f

def next (x : Row) : Row := ⟨x.b,x.c,x.d,x.e,x.f,x.a⟩
def prev (x : Row) : Row := ⟨x.f,x.a,x.b,x.c,x.d,x.e⟩

theorem shift {x y z : Row} (h : Layer x y z) (hp : proper x)
    (ht : triple x) : y = next x ∨ y = prev x := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  have a := backtrack _ _ _ _ _ h₁
  have b := backtrack _ _ _ _ _ h₂
  have c := backtrack _ _ _ _ _ h₃
  have d := backtrack _ _ _ _ _ h₄
  have e := backtrack _ _ _ _ _ h₅
  have f := backtrack _ _ _ _ _ h₆
  simp [proper, triple] at hp ht
  unfold next prev
  grind [Ring]

theorem transport {x y z : Row} (h : Layer x y z) (hp : proper x)
    (ht : triple x) : proper y ∧ triple y := by
  rcases shift h hp ht with h | h <;> subst y <;>
    simp [proper, triple, next, prev] at * <;> grind

def hit (k a : Color) : Nat := if a = k then 1 else 0

def tally (k : Color) (x : Row) : Nat :=
  hit k x.a + hit k x.b + hit k x.c + hit k x.d + hit k x.e + hit k x.f

private theorem check_fourth : ∀ a b c k t : Color,
    (a != b && b != c && c != a && a != k && b != k && c != k &&
     a != t && b != t && c != t && t != k) = false := by
  decide +kernel

theorem fourth :
    ∀ a b c k t : Color, a ≠ b → b ≠ c → c ≠ a →
      a ≠ k → b ≠ k → c ≠ k → a ≠ t → b ≠ t → c ≠ t → t = k := by
  intro a b c k t h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  have hc := check_fourth a b c k t
  simpa [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉] using hc

theorem forced_centers {x y z : Row} (h : Layer x y z) (hp : proper x)
    (ht : triple x) (k : Color) (ha : x.a ≠ k) (hb : x.b ≠ k) (hc : x.c ≠ k) :
    z.a = k ∧ z.d = k := by
  have step := shift h hp ht
  simp [proper, triple] at hp ht
  have ab : x.a ≠ x.b := by grind
  have bc : x.b ≠ x.c := by grind
  have ca : x.c ≠ x.a := by grind
  have hd : x.d = x.a := ht.1.1.symm
  have he : x.e = x.b := ht.1.2.symm
  have hf : x.f = x.c := ht.2.symm
  have h₁ := h.1
  have h₄ := h.2.2.2.1
  clear h
  rw [hd, he] at h₄
  have choose := fun t => fourth x.a x.b x.c k t ab bc ca ha hb hc
  constructor
  · have ex := h₁.2.2.2.2
    refine choose _ ex.1 ex.2.1 ?_
    rcases step with s|s
    · change x.c ≠ z.a
      rw [s] at ex
      exact ex.2.2.1
    · rw [s] at ex
      rw [←hf]
      exact ex.2.2.2
  · have ex := h₄.2.2.2.2
    refine choose _ ex.1 ex.2.1 ?_
    rcases step with s|s
    · rw [s] at ex
      rw [←hf]
      exact ex.2.2.1
    · rw [s] at ex
      exact ex.2.2.2

theorem layer_count {x y z : Row} (h : Layer x y z) (hp : proper x)
    (ht : triple x) (k : Color) : 2 ≤ tally k x + tally k z := by
  have hf := forced_centers h hp ht k
  simp [triple] at ht
  unfold tally
  by_cases a : x.a = k
  · have d : x.d = k := by grind
    simp only [hit, a, d, if_pos]
    omega
  by_cases b : x.b = k
  · have e : x.e = k := by grind
    simp only [hit, b, e, if_pos]
    omega
  by_cases c : x.c = k
  · have f : x.f = k := by grind
    simp only [hit, c, f, if_pos]
    omega
  obtain ⟨p,q⟩ := hf a b c
  simp only [hit, p,q, if_pos]
  omega

/-- The first n rings, omitting the terminal ring, and the 6n face centers. -/
def total (k : Color) (rings centers : Nat → Row) : Nat → Nat
  | 0 => 0
  | n+1 => total k rings centers n + tally k (rings n) + tally k (centers n)

variable {V : Type}

/-- Every color appears at least 2n times in the first n layers. -/
theorem tube_lower_bound (B : Base V) (h : Certified B) (col : V → Color)
    (hc : Colored B col) (rings centers : Nat → Row)
    (start : rings 0 = B.rim.map col) (n : Nat)
    (steps : ∀ i < n, Layer (rings i) (rings (i+1)) (centers i))
    (k : Color) : 2*n ≤ total k rings centers n := by
  have aux : proper (rings n) ∧ triple (rings n) ∧ 2*n ≤ total k rings centers n := by
    induction n with
    | zero =>
      rw [start]
      exact ⟨hc.1, forced_rim B h col hc, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨hp, ht, hm⟩ := ih (fun i hi => steps i (by omega))
      have hs := steps n (by omega)
      have hh := layer_count hs hp ht k
      obtain ⟨hp', ht'⟩ := transport hs hp ht
      refine ⟨hp', ht', ?_⟩
      simp only [total]
      omega
  exact aux.2.2

end Tubes
