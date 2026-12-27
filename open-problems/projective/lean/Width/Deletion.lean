import Width.Support

/-! Local parity cancellation from a two-coloring off the deletion set and
    a signing on it. Finite tests concern only directed edges and 4-tuples
    of six decorated vertex colors. -/
namespace Width

abbrev Mark := Bool × Option Bool

def good (i : Bool) (x y : Mark) : Bool :=
  match x.2, y.2 with
  | none, none => !i || (x.1 ^^ y.1)
  | some p, some q => (p ^^ q) == i
  | _, _ => true

def direction (x y : Mark) : Bool :=
  if x.1 == y.1 then x.1 ^^ (x.2.getD (!y.2.getD false)) else x.1

def marks : List Mark :=
  [(false,none), (true,none), (false,some false), (true,some false),
   (false,some true), (true,some true)]

theorem in_marks (x : Mark) : x ∈ marks := by
  rcases x with ⟨a,b⟩
  cases b with
  | none => cases a <;> decide
  | some c => cases a <;> cases c <;> decide

theorem rev_dir (x y : Mark) (e : good true x y) :
    direction x y = !direction y x := by
  have H : (marks.all fun a => marks.all fun b =>
      !good true a b || (direction a b == !direction b a)) = true := by decide +kernel
  simpa [e] using List.all_eq_true.mp (List.all_eq_true.mp H x (in_marks x)) y (in_marks y)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 6000 in
theorem cancellation (a b c d : Mark)
    (e : good true a b) (f : good true b c) (g : good true c d) (h : good true d a)
    (i : good false a c) (j : good false b d) :
    (direction a b ^^ direction b c ^^ direction c d ^^ direction d a) = false := by
  have H : (marks.all fun u => marks.all fun v => marks.all fun w => marks.all fun z =>
      !(good true u v && good true v w && good true w z && good true z u &&
        good false u w && good false v z) ||
      !(direction u v ^^ direction v w ^^ direction w z ^^ direction z u)) = true := by
    decide +kernel
  have H₁ := List.all_eq_true.mp H a (in_marks a)
  have H₂ := List.all_eq_true.mp H₁ b (in_marks b)
  have H₃ := List.all_eq_true.mp H₂ c (in_marks c)
  simpa [e,f,g,h,i,j] using List.all_eq_true.mp H₃ d (in_marks d)

theorem deletion (F : MapData) (obs : Blocked F)
    {h : V → V → Int} (height : Heights F h) (S : List V) (len : S.length < 7) :
    ¬Colorable F S Bool := by
  rintro ⟨c,hc⟩
  obtain ⟨p,hp⟩ := color_support F S len height
  let m := fun x => (c x, if x ∈ S then some (p x) else none)
  apply obs (fun x y => direction (m x) (m y))
  intro f hf
  have pair (x y : V) (b : Bool) (e : (x,y,b) ∈ steps f)
      (edge : b = true → Edge F x y) : good b (m x) (m y) := by
    have H := hp x y b
    by_cases tx : x ∈ S <;> by_cases ty : y ∈ S
    · simp [good,m,tx,ty,H tx ty ⟨f,hf,.inl e⟩]
    · simp [good,m,tx,ty]
    · simp [good,m,tx,ty]
    cases b
    · simp [good,m,tx,ty]
    have hn := hc x y (edge rfl) tx ty
    cases hx : c x <;> cases hy : c y <;> simp [good,m,tx,ty,hx,hy] at *
  obtain ⟨e₁,e₂,e₃,e₄⟩ := face_edges F f hf
  have h₁ := pair _ _ true (by simp [steps]) (fun _ => e₁)
  have h₂ := pair _ _ true (by simp [steps]) (fun _ => e₂)
  have h₃ := pair _ _ true (by simp [steps]) (fun _ => e₃)
  have h₄ := pair _ _ true (by simp [steps]) (fun _ => e₄)
  have i := pair f.a f.c false (by simp [steps]) (by simp)
  have j := pair f.b f.d false (by simp [steps]) (by simp)
  refine ⟨cancellation _ _ _ _ h₁ h₂ h₃ h₄ i j, ?_⟩
  intro t ht
  simp only [boundary, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact rev_dir _ _ h₁
  · exact rev_dir _ _ h₂
  · exact rev_dir _ _ h₃
  · exact rev_dir _ _ h₄

end Width
