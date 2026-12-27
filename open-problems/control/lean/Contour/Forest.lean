import Contour.Basic
import Mathlib.Data.List.Chain

/-!
# Small sets in Cayley graphs with large girth

Edges are counted as directed, labelled pairs. A small nonempty finite
set contains a vertex of degree at most one. Otherwise a nonbacktracking
walk would have more distinct vertices than the set.
-/

noncomputable section
open Classical Finset

namespace Contour
variable {G α : Type} [Group G] (d : α → G)

/-- Product distinct from one for every nonempty reduced word of length ≤ M. -/
def Girth (M : ℕ) :=
  ∀ w : List α, w ≠ [] → w.length ≤ M → w.IsChain (· ≠ ·) → (w.map d).prod ≠ 1

variable [Fintype α]

def arrows (A B : Finset G) : Finset (G × α) :=
  (A ×ˢ univ).filter fun z ↦ z.1 * d z.2 ∈ B

def hood (A : Finset G) : Finset G :=
  A ∪ (A ×ˢ univ).image (fun z ↦ z.1 * d z.2)

variable {A B C : Finset G}

@[simp] theorem mem_arrows {z : G × α} :
    z ∈ arrows d A B ↔ z.1 ∈ A ∧ z.1 * d z.2 ∈ B := by
  simp [arrows]

theorem arrows_mono (h : A ⊆ B) : arrows d A C ⊆ arrows d B C := by
  intro z hz
  obtain ⟨hx,hy⟩ := (mem_arrows d).mp hz
  exact (mem_arrows d).mpr ⟨h hx,hy⟩

theorem flip_arrows (h : ∀ i, d i * d i = 1) (A B : Finset G) :
    (arrows d A B).card = (arrows d B A).card := by
  let f (z : G × α) := (z.1 * d z.2,z.2)
  have aux {U V : Finset G} (z : G × α) (hz : z ∈ arrows d U V) :
      f z ∈ arrows d V U := by
    obtain ⟨hx,hy⟩ := (mem_arrows d).mp hz
    exact (mem_arrows d).mpr ⟨hy,by simpa [f,mul_assoc,h] using hx⟩
  have inv (z : G × α) : f (f z) = z := by simp [f,mul_assoc,h]
  exact card_bij' (fun z _ ↦ f z) (fun z _ ↦ f z) aux aux
    (fun z _ ↦ inv z) (fun z _ ↦ inv z)

theorem split_arrows (h : A ⊆ B) (C : Finset G) :
    (arrows d B C).card ≤ (arrows d A C).card + (arrows d (B \ A) C).card := by
  have he : arrows d B C = arrows d A C ∪ arrows d (B \ A) C := by
    ext z
    simp only [mem_arrows,mem_union,mem_sdiff]
    by_cases hz : z.1 ∈ A
    · simp [hz,h hz]
    simp [hz]
  rw [he]
  exact card_union_le _ _

theorem crossing (h : A ⊆ B) (hi : ∀ i, d i * d i = 1) :
    2 * (arrows d A B).card ≤ (arrows d B B).card + (arrows d A A).card := by
  have hu : arrows d A B ∪ arrows d B A ⊆ arrows d B B := by
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · exact arrows_mono d h hz
    obtain ⟨hx,hy⟩ := (mem_arrows d).mp hz
    exact (mem_arrows d).mpr ⟨hx,h hy⟩
  have hv : arrows d A B ∩ arrows d B A ⊆ arrows d A A := by
    intro z hz
    obtain ⟨hl,hr⟩ := mem_inter.mp hz
    exact (mem_arrows d).mpr ⟨((mem_arrows d).mp hl).1, ((mem_arrows d).mp hr).2⟩
  have he := Nat.add_le_add (card_le_card hu) (card_le_card hv)
  rw [card_union_add_card_inter, flip_arrows d hi B A, ← two_mul] at he
  exact he

theorem full_arrows (A : Finset G) :
    (arrows d A (hood d A)).card = A.card * Fintype.card α := by
  have he : arrows d A (hood d A) = A ×ˢ univ := by
    ext z
    simp only [mem_arrows,Finset.mem_product,mem_univ,and_true]
    exact ⟨And.left,fun hx ↦ ⟨hx,mem_union_right _ (mem_image_of_mem _
      (Finset.mem_product.mpr ⟨hx,mem_univ z.2⟩))⟩⟩
  simp [he]

theorem card_hood (A : Finset G) :
    (hood d A).card ≤ (Fintype.card α + 1) * A.card := by
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add_left card_image_le _).trans
  rw [card_product,card_univ]
  exact le_of_eq (by ring)

variable {d} {M : ℕ}

omit [Fintype α] in
private theorem Girth.walk_injective (hg : Girth d M) {w : List α}
    (hw : w.IsChain (· ≠ ·)) (hm : w.length ≤ M) (x : G) :
    Function.Injective (fun i : Fin (w.length+1) ↦ x * ((w.take i.val).map d).prod) := by
  have aux (i j : ℕ) (hij : i < j) (hj : j ≤ w.length) :
      x * ((w.take i).map d).prod ≠ x * ((w.take j).map d).prod := by
    let u := (w.take j).drop i
    have hu : u.length = j-i := by simp [u,min_eq_left hj]
    have hn := hg u (List.ne_nil_of_length_pos (by omega)) (by omega) ((hw.take j).drop i)
    have hcat : w.take i ++ u = w.take j := by
      have ht := List.take_append_drop i (w.take j)
      rwa [List.take_take,min_eq_left hij.le] at ht
    intro he
    rw [← hcat,List.map_append,List.prod_append,mul_left_cancel_iff] at he
    exact hn (mul_left_cancel (he.symm.trans (mul_one _).symm))
  intro i j he
  apply Fin.ext
  exact le_antisymm (le_of_not_gt fun h ↦ aux _ _ h (by omega) he.symm)
    (le_of_not_gt fun h ↦ aux _ _ h (by omega) he)

private theorem long_walk
    (ha : ∀ x ∈ A, 1 < (arrows d {x} A).card)
    (n : ℕ) (x : G) (hx : x ∈ A) (a : α) :
    ∃ w : List α, w.length = n ∧ (a::w).IsChain (· ≠ ·) ∧
      ∀ i, x * ((w.take i).map d).prod ∈ A := by
  induction n generalizing x a with
  | zero => exact ⟨[],rfl,by simp, by simp [hx]⟩
  | succ n ih =>
    have step : ∃ b, a ≠ b ∧ x*d b ∈ A := by
      by_contra! h
      have hu : ∀ z ∈ arrows d {x} A, z = (x,a) := by
        rintro ⟨y,b⟩ hz
        simp at hz
        obtain ⟨rfl,hb⟩ := hz
        have eq : a = b := by_contra fun hn ↦ h b hn hb
        rw [eq]
      exact (ha x hx).not_ge (card_le_one_iff.mpr fun {y z} hy hz ↦
        (hu _ hy).trans (hu _ hz).symm)
    obtain ⟨b,hab,hb⟩ := step
    obtain ⟨w,hn,hw,ht⟩ := ih _ hb b
    refine ⟨b::w,by simp [hn],List.isChain_cons_cons.mpr ⟨hab,hw⟩,?_⟩
    rintro (_|i)
    · simpa using hx
    simpa [mul_assoc] using ht i

private theorem Girth.leaf [Nonempty α] (hg : Girth d M)
    (hne : A.Nonempty) (hm : A.card ≤ M) : ∃ x ∈ A, (arrows d {x} A).card ≤ 1 := by
  by_contra! ha
  obtain ⟨x,hx⟩ := hne
  obtain ⟨w,hn,hw,ht⟩ := long_walk ha A.card x hx (Classical.arbitrary α)
  let f (i : Fin (w.length+1)) : ↥A := ⟨_,ht i.val⟩
  have hi : Function.Injective f := by
    intro i j he
    exact hg.walk_injective hw.tail (by simpa [hn] using hm) x (congrArg Subtype.val he)
  have h := Fintype.card_le_of_injective f hi
  simp [hn] at h

theorem Girth.forest [Nonempty α] (hg : Girth d M) (hi : ∀ i, d i*d i=1)
    (hne : A.Nonempty) (hm : A.card ≤ M) : (arrows d A A).card < 2*A.card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    obtain ⟨x,hx,hl⟩ := hg.leaf hne hm
    let B := A.erase x
    have hs : B ⊂ A := erase_ssubset hx
    have hcard : B.card + 1 = A.card := card_erase_add_one hx
    have hd : A \ B = {x} := by
      ext y
      simp only [B,mem_sdiff,mem_erase,mem_singleton]
      by_cases h : y = x <;> simp [h,hx]
    have a := split_arrows d hs.1 A
    rw [hd,flip_arrows d hi B A] at a
    by_cases hb : B.Nonempty
    · have hsmall := ih B hs hb (by omega)
      have c := split_arrows d hs.1 B
      rw [hd,flip_arrows d hi {x} B] at c
      have e := card_le_card (arrows_mono (C := {x}) d hs.1)
      rw [flip_arrows d hi A {x}] at e
      omega
    · have hz : B = ∅ := not_nonempty_iff_eq_empty.mp hb
      rw [hz] at hd
      simp at hd
      rw [← hd] at hl
      have := Finset.card_pos.mpr hne
      omega

theorem Girth.expands [Nonempty α] (hg : Girth d M) (hi : ∀ i, d i*d i=1)
    (hne : A.Nonempty) (hm : (Fintype.card α + 1)*A.card ≤ M) :
    (Fintype.card α-1)*A.card < (hood d A).card := by
  have hs : A ⊆ hood d A := subset_union_left
  have hb := (card_hood d A).trans hm
  have h1 := hg.forest hi hne ((card_le_card hs).trans hb)
  have h2 := hg.forest hi (hne.mono hs) hb
  have h3 := crossing d hs hi
  rw [full_arrows, Nat.mul_comm A.card] at h3
  rw [Nat.sub_mul,one_mul]
  have hpos := Finset.card_pos.mpr (hne.mono hs)
  omega

end Contour
