import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Basic

/-!
# Compressing labelled copies using a finite excess of outgoing arrows

An arrow of colour `j` runs from `x ∈ E j` to `g j x`. At each point we read
the colours of the outgoing and incoming arrows. If there are strictly more
outgoing arrows, there is room to route one extra source label. The routing
depends only on these two finite sets of colours, so all its fibres are
measurable. No order on the points of the space is used.
-/

open scoped Classical

namespace Slots

variable {J X : Type*} [Fintype J]

/-- The extra source label is `none`. For the other labels only colours
that are not used by an outgoing arrow need local destinations. -/
private noncomputable def spare (o : Finset J) : Finset (Option J) :=
  (o.map Function.Embedding.some)ᶜ

private noncomputable def fill (o i : Finset J) (h : i.card < o.card) :
    ↥(spare o) ↪ ↥(iᶜ : Finset J) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_coe, spare, Finset.card_compl, Fintype.card_option, Finset.card_map]
    omega))

variable [Nonempty J]

/-- The first coordinate specifies the destination label. The second is
either the colour of the arrow or `none` for the identity. Values for a
pattern failing the strict inequality will only be used outside the set. -/
private noncomputable def plan (o i : Finset J) (a : Option J) : J × Option J :=
  if h : i.card < o.card then
    if ha : a ∈ spare o then ((fill o i h ⟨a, ha⟩).val, none)
    else (a.getD (Classical.arbitrary J), a)
  else (Classical.arbitrary J, none)

omit [Nonempty J] in
private lemma occupied {o : Finset J} {a : Option J} (ha : a ∉ spare o) :
    ∃ j ∈ o, a = some j := by
  have hm : a ∈ o.map Function.Embedding.some := by
    simpa [spare] using ha
  obtain ⟨j, hj, hj'⟩ := Finset.mem_map.mp hm
  exact ⟨j, hj, hj'.symm⟩

private lemma leaves {o i : Finset J} (h : i.card < o.card) {a : Option J}
    {k j : J} (hp : plan o i a = (k, some j)) :
    a = some j ∧ k = j ∧ j ∈ o := by
  by_cases ha : a ∈ spare o
  · simp [plan, h, ha] at hp
  · obtain ⟨s, hs, rfl⟩ := occupied ha
    simp [plan, h, ha] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨rfl, rfl, hs⟩

private lemma stays {o i : Finset J} (h : i.card < o.card) {a : Option J}
    {k : J} (hp : plan o i a = (k, none)) :
    k ∉ i ∧ ∃ ha : a ∈ spare o, (fill o i h ⟨a, ha⟩).val = k := by
  by_cases ha : a ∈ spare o
  · have eq : (fill o i h ⟨a, ha⟩).val = k := by simpa [plan, h, ha] using hp
    refine ⟨?_, ha, eq⟩
    rw [← eq]
    exact Finset.mem_compl.mp (fill o i h ⟨a, ha⟩).property
  · obtain ⟨s, _, rfl⟩ := occupied ha
    simp [plan, h, ha] at hp

private lemma stays_injective {o i : Finset J} (h : i.card < o.card) {a b : Option J}
    {k : J} (ha : plan o i a = (k, none)) (hb : plan o i b = (k, none)) : a = b := by
  obtain ⟨_, ha', ea⟩ := stays h ha
  obtain ⟨_, hb', eb⟩ := stays h hb
  exact congrArg Subtype.val ((fill o i h).injective
    (show fill o i h ⟨a, ha'⟩ = fill o i h ⟨b, hb'⟩ from
      Subtype.ext (ea.trans eb.symm)))

private noncomputable def hit (E : J → Set X) (x : X) : Finset J :=
  Finset.univ.filter fun j => x ∈ E j

omit [Nonempty J] in
@[simp] private lemma mem_hit {E : J → Set X} {x : X} {j : J} :
    j ∈ hit E x ↔ x ∈ E j := by simp [hit]

omit [Nonempty J] in
private lemma hit_measurable [MeasurableSpace X] {E : J → Set X}
    (h : ∀ j, MeasurableSet (E j)) (s : Finset J) :
    MeasurableSet {x | hit E x = s} := by
  have e : {x | hit E x = s} = ⋂ j, {x | x ∈ E j ↔ j ∈ s} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.ext_iff, mem_hit]
  rw [e]
  apply MeasurableSet.iInter
  intro j
  by_cases hj : j ∈ s
  · simpa [hj] using h j
  · simpa [hj, Set.compl_def] using (h j).compl

private lemma plan_measurable [MeasurableSpace X] {E I : J → Set X}
    (he : ∀ j, MeasurableSet (E j)) (hi : ∀ j, MeasurableSet (I j))
    (a : Option J) (k : J × Option J) :
    MeasurableSet {x | plan (hit E x) (hit I x) a = k} := by
  let cells := {p : Finset J × Finset J // plan p.1 p.2 a = k}
  have e : {x | plan (hit E x) (hit I x) a = k} =
      ⋃ p : cells, {x | hit E x = p.val.1} ∩ {x | hit I x = p.val.2} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · exact fun h => ⟨⟨(hit E x, hit I x), h⟩, rfl, rfl⟩
    · rintro ⟨p, ho, hi'⟩
      rw [ho, hi']
      exact p.property
  rw [e]
  exact MeasurableSet.iUnion fun _ => (hit_measurable he _).inter (hit_measurable hi _)

/-- A missing colour means the point stays put. -/
def move (g : J → X → X) : Option J → X → X
  | none => id
  | some j => g j

/-- Apply the selected move and change the label. -/
def applyRoute (g : J → X → X) (r : Option J → X → J × Option J)
    (p : Option J × X) : J × X :=
  ((r p.1 p.2).1, move g (r p.1 p.2).2 p.2)

/-- The finite routing step. Each colour acts injectively on its own
measurable domain with measurable image. A pointwise strict excess of
outgoing over incoming colours throughout `A` gives a piecewise injection from
`card J + 1` copies into `card J` copies. The selector has measurable fibres. -/
theorem compress [MeasurableSpace X] (A : Set X) (E : J → Set X) (g : J → X → X)
    (ht : ∀ j, g j '' E j ⊆ A)
    (he : ∀ j, MeasurableSet (E j)) (hi : ∀ j, MeasurableSet (g j '' E j))
    (hg : ∀ j, Set.InjOn (g j) (E j))
    (h : ∀ x ∈ A, (Finset.univ.filter (fun j => x ∈ g j '' E j)).card <
      (Finset.univ.filter (fun j => x ∈ E j)).card) :
    ∃ r : Option J → X → J × Option J, (∀ a k, MeasurableSet {x | r a x = k}) ∧
      Set.MapsTo (applyRoute g r) (Set.univ ×ˢ A) (Set.univ ×ˢ A) ∧
      Set.InjOn (applyRoute g r) (Set.univ ×ˢ A) := by
  let I := fun j => g j '' E j
  let r := fun a x => plan (hit E x) (hit I x) a
  have good (x) (hx : x ∈ A) : (hit I x).card < (hit E x).card := h x hx
  refine ⟨r, fun a k => plan_measurable (I := I) he hi a k, ?_, ?_⟩
  · rintro ⟨a, x⟩ hx
    refine ⟨Set.mem_univ _, ?_⟩
    change move g (r a x).2 x ∈ A
    obtain ⟨k, _ | j, hp⟩ := Prod.exists.mp (show ∃ p, r a x = p from ⟨_, rfl⟩)
    · rw [hp]
      exact hx.2
    · rw [hp]
      exact ht j ⟨x, mem_hit.mp (leaves (good x hx.2) hp).2.2, rfl⟩
  · rintro ⟨a, x⟩ hx ⟨b, y⟩ hy e
    change ((r a x).1, move g (r a x).2 x) = ((r b y).1, move g (r b y).2 y) at e
    obtain ⟨k, u, hp⟩ := Prod.exists.mp (show ∃ p, r a x = p from ⟨_, rfl⟩)
    obtain ⟨l, v, hq⟩ := Prod.exists.mp (show ∃ p, r b y = p from ⟨_, rfl⟩)
    rw [hp, hq] at e
    change (k, move g u x) = (l, move g v y) at e
    obtain ⟨rfl, eq⟩ := Prod.mk.inj e
    cases u <;> cases v
    · change x = y at eq
      subst y
      exact Prod.ext (stays_injective (good x hx.2) hp hq) rfl
    · rename_i j
      obtain ⟨_, rfl, hj⟩ := leaves (good y hy.2) hq
      exact ((stays (good x hx.2) hp).1 (mem_hit.mpr ⟨y, mem_hit.mp hj, eq.symm⟩)).elim
    · rename_i j
      obtain ⟨_, rfl, hj⟩ := leaves (good x hx.2) hp
      exact ((stays (good y hy.2) hq).1 (mem_hit.mpr ⟨x, mem_hit.mp hj, eq⟩)).elim
    · rename_i j l
      obtain ⟨ha, rfl, hj⟩ := leaves (good x hx.2) hp
      obtain ⟨hb, rfl, hl⟩ := leaves (good y hy.2) hq
      exact Prod.ext (ha.trans hb.symm) (hg _ (mem_hit.mp hj) (mem_hit.mp hl) eq)

end Slots

namespace Slots

variable {X : Type*} {I J K L : Type}

/-- A finite family of moves indexed by `L` and a selector on each source
copy determine a map of labelled spaces. -/
def realize (u : L → X → X) (r : I → X → J × L) (p : I × X) : J × X :=
  ((r p.1 p.2).1, u (r p.1 p.2).2 p.2)

variable [MeasurableSpace X] {A : Set X} {M : (X → X) → Prop}

/-- Pull a family of measurable tests back along a finite-valued selector. -/
private lemma select_measurable [Fintype L] {s : X → L}
    (hs : ∀ l, MeasurableSet {x | s x = l}) (P : L → X → Prop)
    (hP : ∀ l, MeasurableSet {x | P l x}) :
    MeasurableSet {x | P (s x) x} := by
  have eq : {x | P (s x) x} = ⋃ l : L, {x | s x = l} ∩ {x | P l x} := by
    ext x
    simp
  rw [eq]
  exact MeasurableSet.iUnion fun l => (hs l).inter (hP l)

/-- A finite list of allowed measurable moves yields a measurable
piecewise injection of the copies labelled by `I` into those labelled by `J`. -/
def Reduces (A : Set X) (M : (X → X) → Prop) (I J : Type) : Prop :=
  ∃ (L : Type) (_ : Fintype L) (u : L → X → X) (r : I → X → J × L),
    (∀ l, M (u l)) ∧ (∀ l, Measurable (u l)) ∧
    (∀ a k, MeasurableSet {x | r a x = k}) ∧
    Set.MapsTo (realize u r) (Set.univ ×ˢ A) (Set.univ ×ˢ A) ∧
    Set.InjOn (realize u r) (Set.univ ×ˢ A)

/-- Composition keeps the list of available moves finite. -/
theorem Reduces.trans [Fintype J] [Fintype K] (h : Reduces A M I J)
    (h' : Reduces A M J K) (mcomp : ∀ {f g}, M f → M g → M (f ∘ g)) :
    Reduces A M I K := by
  obtain ⟨L, _, u, r, hu, mu, hr, tr, ir⟩ := h
  obtain ⟨N, _, v, s, hv, mv, hs, ts, is'⟩ := h'
  let w := fun p : L × N => v p.2 ∘ u p.1
  let t := fun a x =>
    let p := r a x
    let q := s p.1 (u p.2 x)
    (q.1, p.2, q.2)
  refine ⟨L × N, inferInstance, w, t, fun p => mcomp (hv _) (hu _),
    fun p => (mv _).comp (mu _), ?_, ts.comp tr, is'.comp ir tr⟩
  intro a k
  apply select_measurable (hr a) (fun p x =>
    let q := s p.1 (u p.2 x)
    (q.1, p.2, q.2) = k)
  intro p
  apply select_measurable (s := fun x => s p.1 (u p.2 x))
    (fun q => (hs p.1 q).preimage (mu p.2)) (fun q _ => (q.1, p.2, q.2) = k)
  intro q
  by_cases hq : (q.1, p.2, q.2) = k <;> simp [hq]

/-- Add one untouched source and one untouched target to a given injection. -/
theorem Reduces.extra [Fintype J] {m : ℕ} (h : Reduces A M (Fin m) J)
    (mid : M id) : Reduces A M (Fin (m + 1)) (Option J) := by
  obtain ⟨L, _, u, r, hu, mu, hr, tr, ir⟩ := h
  let v : Option L → X → X := move u
  let branch := fun p : J × L => (some p.1, some p.2)
  let t : Fin (m + 1) → X → Option J × Option L :=
    fun a => Fin.cases (fun _ => (none, none)) (fun b x => branch (r b x)) a
  have t0 (x : X) : realize v t (0, x) = (none, x) := rfl
  have t1 (a : Fin m) (x : X) : realize v t (a.succ, x) =
      (some (realize u r (a, x)).1, (realize u r (a, x)).2) := rfl
  refine ⟨Option L, inferInstance, v, t, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_|l)
    · exact mid
    · exact hu l
  · rintro (_|l)
    · exact measurable_id
    · exact mu l
  · intro a k
    cases a using Fin.cases with
    | zero =>
      change MeasurableSet {_x : X | (none, none) = k }
      by_cases h : (none, none) = k <;> simp [h]
    | succ b =>
      apply select_measurable (hr b) (fun p _ => branch p = k)
      intro p
      by_cases h : branch p = k <;> simp [h]
  · rintro ⟨a, x⟩ hx
    cases a using Fin.cases with
    | zero => exact ⟨Set.mem_univ _, hx.2⟩
    | succ b => exact ⟨Set.mem_univ _, (tr (x := (b, x)) ⟨Set.mem_univ _, hx.2⟩).2⟩
  · rintro ⟨a, x⟩ hx ⟨b, y⟩ hy e
    cases a using Fin.cases <;> cases b using Fin.cases
    · rw [t0, t0] at e
      exact Prod.ext rfl (Prod.mk.inj e).2
    · rw [t0, t1] at e
      cases (Prod.mk.inj e).1
    · rw [t1, t0] at e
      cases (Prod.mk.inj e).1
    · rename_i i j
      rw [t1, t1] at e
      have eq : realize u r (i, x) = realize u r (j, y) :=
        Prod.ext (Option.some.inj (Prod.mk.inj e).1) (Prod.mk.inj e).2
      have hxy := ir ⟨Set.mem_univ _, hx.2⟩ ⟨Set.mem_univ _, hy.2⟩ eq
      exact Prod.ext (congrArg Fin.succ (Prod.mk.inj hxy).1) (Prod.mk.inj hxy).2

/-- One step from `Option J` to `J` suffices to absorb any finite number of
source labels, by adjoining a fresh source and applying one more step. -/
theorem iterate [Fintype J] (A : Set X) (g : J → X → X)
    (r : Option J → X → J × Option J)
    (hr : ∀ a k, MeasurableSet {x | r a x = k})
    (ht : Set.MapsTo (applyRoute g r) (Set.univ ×ˢ A) (Set.univ ×ˢ A))
    (hi : Set.InjOn (applyRoute g r) (Set.univ ×ˢ A))
    (M : (X → X) → Prop) (hM : ∀ j, M (g j)) (mid : M id)
    (mcomp : ∀ {f g}, M f → M g → M (f ∘ g)) (hg : ∀ j, Measurable (g j)) (m : ℕ) :
    Reduces A M (Fin m) J := by
  have step : Reduces A M (Option J) J := by
    refine ⟨Option J, inferInstance, move g, r, ?_, ?_, hr, ht, hi⟩
    · rintro (_|j)
      · exact mid
      · exact hM j
    · rintro (_|j)
      · exact measurable_id
      · exact hg j
  induction m with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => id, fun a => Fin.elim0 a,
      fun _ => mid, fun _ => measurable_id, fun a => Fin.elim0 a, ?_, ?_⟩
    · rintro ⟨a, x⟩
      exact Fin.elim0 a
    · rintro ⟨a, x⟩
      exact Fin.elim0 a
  | succ m ih => exact (ih.extra mid).trans step mcomp

end Slots
