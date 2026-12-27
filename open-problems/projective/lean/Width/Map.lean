import Width.Walk
/-! An obstruction using only cyclic face data. No surface assumptions. -/
namespace Width

abbrev V := Fin 48
abbrev Dart := V × V

structure Face where
  a : V
  b : V
  c : V
  d : V
  deriving DecidableEq

abbrev MapData := List Face

def boundary (f : Face) : List Dart :=
  [(f.a, f.b), (f.b, f.c), (f.c, f.d), (f.d, f.a)]

def darts (F : MapData) := F.flatMap boundary

def Edge (F : MapData) (x y : V) : Prop :=
  (x,y) ∈ darts F ∨ (y,x) ∈ darts F

def steps (f : Face) : List (V × V × Bool) :=
  [(f.a,f.b,true), (f.b,f.c,true), (f.c,f.d,true), (f.d,f.a,true),
   (f.a,f.c,false), (f.b,f.d,false)]

def Share (F : MapData) (x y : V) (b : Bool) : Prop :=
  ∃ f ∈ F, (x,y,b) ∈ steps f ∨ (y,x,b) ∈ steps f

def Colorable (F : MapData) (S : List V) (K : Type) : Prop :=
  ∃ c : V → K, ∀ x y, Edge F x y → x ∉ S → y ∉ S → c x ≠ c y

def Valid (d : V → V → Bool) (f : Face) : Prop :=
  (d f.a f.b ^^ d f.b f.c ^^ d f.c f.d ^^ d f.d f.a) = false ∧
  ∀ (e : Dart), e ∈ boundary f → d e.1 e.2 = !(d e.2 e.1)

def Blocked (F : MapData) : Prop :=
  ∀ d, (∀ f ∈ F, Valid d f) → False

def total (d : Dart → Bool) : List Dart → Bool
  | [] => false
  | a :: l => d a ^^ total d l

def toggle (a : Dart) (l : List Dart) :=
  if a ∈ l then l.erase a else a :: l

def desc (a : Dart) : Bool := decide (a.2 < a.1)

def canon (a : Dart) : Dart := if desc a then (a.2,a.1) else a

def cancelPairs : List Dart → List Dart
  | [] => []
  | a :: l => toggle (canon a) (cancelPairs l)

theorem xorMove (a b c : Bool) : (a ^^ b ^^ c) = (b ^^ a ^^ c) := by
  rw [Bool.xor_comm a b]

theorem total_erase (d : Dart → Bool) (a : Dart) (l : List Dart)
    (h : a ∈ l) : total d (l.erase a) = (d a ^^ total d l) := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    by_cases eq : b = a
    · subst b
      simp [total]
    · have h' : a ∈ l := by simpa [Ne.symm eq] using h
      rw [List.erase_cons_tail (by simpa using eq), total, ih h', total]
      simp only [← Bool.xor_assoc, Bool.xor_comm (d b) (d a)]

theorem total_toggle (d : Dart → Bool) (a : Dart) (l : List Dart) :
    total d (toggle a l) = (d a ^^ total d l) := by
  unfold toggle
  split
  · exact total_erase _ _ _ (by assumption)
  · rfl

theorem orient_total (d : Dart → Bool) (L : List Dart)
    (h : ∀ a ∈ L, d a = !(d (a.2,a.1))) :
    total d L = (total desc L ^^ total d (cancelPairs L)) := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    have e : d a = (desc a ^^ d (canon a)) := by
      unfold canon
      cases ha : desc a
      · simp
      · simpa using h a (by simp)
    rw [total, e, ih (fun b hb => h b (by simp [hb])), total, cancelPairs, total_toggle]
    generalize desc a = x
    generalize d (canon a) = y
    generalize total desc l = z
    generalize total d (cancelPairs l) = w
    cases x <;> cases y <;> cases z <;> cases w <;> rfl

theorem valid_total (F : MapData) (d : V → V → Bool)
    (h : ∀ f ∈ F, Valid d f) :
    total (fun a => d a.1 a.2) (darts F) = false := by
  induction F with
  | nil => rfl
  | cons f F ih =>
    have hf := (h f (by simp)).1
    have ht := ih (fun g hg => h g (by simp [hg]))
    simp only [darts, List.flatMap_cons, boundary, List.cons_append, List.nil_append,
      total, ← Bool.xor_assoc, hf, Bool.false_xor]
    exact ht

theorem obstruction (F : MapData) (pairs : cancelPairs (darts F) = [])
    (odd : total desc (darts F) = true) : Blocked F := by
  intro d hd
  have ha : ∀ a ∈ darts F, d a.1 a.2 = !d a.2 a.1 := by
    intro a ha
    obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp ha
    exact (hd f hf).2 _ he
  have eq := orient_total (fun a => d a.1 a.2) _ ha
  rw [valid_total F d hd, pairs, odd] at eq
  contradiction

theorem face_edges (F : MapData) (f : Face) (hf : f ∈ F) :
    Edge F f.a f.b ∧ Edge F f.b f.c ∧ Edge F f.c f.d ∧ Edge F f.d f.a := by
  have H (x y : V) (p : (x,y) ∈ boundary f) : Edge F x y :=
    .inl (List.mem_flatMap.mpr ⟨f,hf,p⟩)
  exact ⟨H _ _ (by simp [boundary]), H _ _ (by simp [boundary]),
         H _ _ (by simp [boundary]), H _ _ (by simp [boundary])⟩

private theorem colors3 :
    ∀ a b c d : Fin 3, a ≠ b → b ≠ c → c ≠ d → d ≠ a →
      (decide (a < b) ^^ decide (b < c) ^^ decide (c < d) ^^ decide (d < a)) = false := by
  decide +kernel

theorem not_three (F : MapData) (ho : Blocked F) : ¬Colorable F [] (Fin 3) := by
  rintro ⟨c,hc⟩
  apply ho (fun x y => decide (c x < c y))
  intro f hf
  have diff (x y : V) (e : Edge F x y) : c x ≠ c y := hc x y e (by simp) (by simp)
  obtain ⟨e₁,e₂,e₃,e₄⟩ := face_edges F f hf
  constructor
  · exact colors3 _ _ _ _ (diff _ _ e₁) (diff _ _ e₂) (diff _ _ e₃) (diff _ _ e₄)
  · intro a ha
    have h := diff a.1 a.2 (.inl (List.mem_flatMap.mpr ⟨f,hf,ha⟩))
    by_cases hl : c a.1 < c a.2
    · have h₂ : ¬ c a.2 < c a.1 := by omega
      simp [hl,h₂]
    have h₂ : c a.2 < c a.1 := by omega
    simp [hl,h₂]

end Width
