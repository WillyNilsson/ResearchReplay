import Width.Map
/-! An integer lower bound on lengths of odd closed walks in the auxiliary
graph whose two kinds of adjacency are cofacial and opposite. -/
namespace Width

def reflected (s : Bool) (x : Int) : Int := if s then 14 - x else x

def Safe (h : V → V → Int) (r x y : V) (b : Bool) : Prop :=
  h r x - 2 ≤ reflected b (h r y) ∧ reflected b (h r y) ≤ h r x + 2

instance (h : V → V → Int) (r x y : V) (b : Bool) :
    Decidable (Safe h r x y b) := by unfold Safe; infer_instance

theorem Safe.symm {h : V → V → Int} {r x y : V} {b : Bool}
    (s : Safe h r x y b) : Safe h r y x b := by
  cases b <;> simp only [Safe, reflected, Bool.false_eq_true, if_false, if_true] at * <;> omega

theorem Safe.step {h : V → V → Int} {r x y : V} {b : Bool}
    (s : Safe h r x y b) (p : Bool) :
    reflected (p ^^ b) (h r y) ≤ reflected p (h r x) + 2 := by
  cases b <;> cases p <;> simp [Safe, reflected] at * <;> omega

def Heights (F : MapData) (h : V → V → Int) :=
  ∀ r : V, h r r = 0 ∧ ∀ x y b, Share F x y b → Safe h r x y b

theorem heights_of_data (F : MapData) (h : V → V → Int)
    (test : ∀ r : V, h r r = 0 ∧
      (F.all fun f => (steps f).all fun e => decide (Safe h r e.1 e.2.1 e.2.2)) = true) :
    Heights F h := by
  intro r
  rcases test r with ⟨eq,ok⟩
  refine ⟨eq, ?_⟩
  rintro x y b ⟨f,hf,hxy|hyx⟩
  · exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok f hf) _ hxy)
  · exact Safe.symm (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok f hf) _ hyx))

theorem Walk.bound {F : MapData} {h : V → V → Int} (height : Heights F h)
    {R : V → V → Bool → Prop} (sub : ∀ x y b, R x y b → Share F x y b)
    {x y : V} {b : Bool} {l : List V} (w : Walk R x y b l) (r : V) (p : Bool) :
    reflected (p ^^ b) (h r y) ≤ reflected p (h r x) + 2 * l.length := by
  induction w generalizing p with
  | nil => simp
  | @cons x y z i j l e _ ih =>
    have u := ((height r).2 x y i (sub _ _ _ e)).step p
    have v := ih (p ^^ i)
    rw [← Bool.xor_assoc, List.length_cons]
    omega

theorem short_bound {F : MapData} {h : V → V → Int} (height : Heights F h)
    {R : V → V → Bool → Prop} (sub : ∀ x y b, R x y b → Share F x y b)
    {x : V} {l : List V} (w : Walk R x x true l) : 7 ≤ l.length := by
  have H := w.bound height sub x false
  simp [reflected, (height x).1] at H
  omega

theorem color_support (F : MapData) (S : List V) (len : S.length < 7)
    {h : V → V → Int} (height : Heights F h) :
    ∃ p : V → Bool, ∀ x y b, x ∈ S → y ∈ S → Share F x y b → (p x ^^ p y) = b := by
  let R := fun x y b => x ∈ S ∧ y ∈ S ∧ Share F x y b
  have symm : ∀ x y b, R x y b → R y x b := by
    rintro x y b ⟨hx,hy,f,hf,he⟩
    exact ⟨hy,hx,f,hf,he.symm⟩
  have bal : ∀ x l, Walk R x x true l → False := by
    intro x l w
    exact small (S := S) (fun _ _ _ r => r.1)
      (fun _ _ v => Nat.lt_of_lt_of_le len (short_bound height (fun _ _ _ r => r.2.2) v)) w
  obtain ⟨p,hp⟩ := sign_potential symm bal
  exact ⟨p,fun x y b hx hy he => hp x y b ⟨hx,hy,he⟩⟩

end Width
