import Contour.Forest
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Counting enlarged components

A finite subgroup contains the labelled edges. Partition it by ambient
monochromatic components. Enlargements of two distinct components with
one color are disjoint, so the labelled growth estimate forces many colors.
-/

noncomputable section
open Classical Finset
open scoped Pointwise

namespace Contour
variable {G α : Type} [Group G] {T W : G} {r s D q : ℕ}

private def connected (T W : G) (r : ℕ) (c : G → Fin q) : Setoid G :=
  ⟨Chain T W r c, fun _ ↦ .refl, fun h ↦ Chain.symm h, fun h k ↦ Chain.trans h k⟩

private def rep (T W : G) (r : ℕ) (c : G → Fin q) (x : G) : G :=
  (Quotient.mk (connected T W r c) x).out

private theorem rep_chain {c : G → Fin q} (x : G) :
    Chain T W r c (rep T W r c x) x :=
  @Quotient.exact G (connected T W r c) _ _ (Quotient.out_eq _)

private theorem rep_eq {c : G → Fin q} {x y : G} (h : Chain T W r c x y) :
    rep T W r c x = rep T W r c y :=
  congrArg Quotient.out (@Quotient.sound G (connected T W r c) _ _ h)

variable [Fintype α] {d : α → G} {A : Finset G}

theorem mem_hood {x : G} :
    x ∈ hood d A ↔ ∃ y ∈ A, x = y ∨ ∃ i, x = y*d i := by
  constructor
  · intro hx
    rcases mem_union.mp hx with hx|hx
    · exact ⟨x,hx,Or.inl rfl⟩
    obtain ⟨⟨y,i⟩,hy,hxy⟩ := mem_image.mp hx
    exact ⟨y,(Finset.mem_product.mp hy).1,Or.inr ⟨i,hxy.symm⟩⟩
  rintro ⟨y,hy,rfl|⟨i,rfl⟩⟩
  · exact mem_union_left _ hy
  exact mem_union_right _ (mem_image_of_mem (fun z : G × α ↦ z.1 * d z.2) (a := (y,i))
    (Finset.mem_product.mpr ⟨hy,mem_univ i⟩))

theorem hood_dist (hs : ∀ i, d i ∈ ball T W s) {x : G} (hx : x ∈ hood d A) :
    ∃ y ∈ A, y⁻¹*x ∈ ball T W s := by
  obtain ⟨y,hy,rfl|⟨i,rfl⟩⟩ := mem_hood.mp hx
  · exact ⟨_,hy,by simp⟩
  exact ⟨y,hy,by simpa using hs i⟩

theorem hood_subset (hs : ∀ i, d i ∈ ball T W s) (A : Finset G) :
    hood d A ⊆ A * ball T W s := by
  intro x hx
  obtain ⟨y,hy,hm⟩ := hood_dist hs hx
  exact mem_mul.mpr ⟨y,hy,_,hm,by simp⟩

variable [Nonempty α] {M : ℕ}

theorem Girth.growth (hg : Girth d M) (hi : ∀ i, d i*d i=1)
    (hs : ∀ i, d i ∈ ball T W s)
    (hne : A.Nonempty) (hm : (Fintype.card α+1)*A.card ≤ M) :
    (Fintype.card α-1)*A.card < (A * ball T W s).card :=
  (hg.expands hi hne hm).trans_le (card_le_card (hood_subset hs A))

theorem Girth.lower (hg : Girth d M) (hi : ∀ i, d i*d i=1)
    (hs : ∀ i, d i ∈ ball T W s) (hr : 2*s ≤ r)
    (K : Subgroup G) [Finite K] (hk : ∀ i, d i ∈ K)
    (hm : (Fintype.card α+1)*5^D ≤ M)
    (hcol : Colors T W q r D) : Fintype.card α ≤ q := by
  obtain ⟨c,hc⟩ := hcol
  let U := (Set.toFinite (K : Set G)).toFinset
  have memU (x : G) : x ∈ U ↔ x ∈ K := Set.Finite.mem_toFinset _
  have un : U.Nonempty := ⟨1,(memU _).mpr K.one_mem⟩
  let f := rep T W r c
  let F := U.image f
  let A (x : G) := U.filter fun y ↦ f y = x
  let B (x : G) := hood d (A x)
  have conn {x y : G} (hy : y ∈ A x) : Chain T W r c x y := by
    have he := (mem_filter.mp hy).2
    rw [←he]
    exact rep_chain _
  have grow (x : G) (hx : x ∈ F) : (Fintype.card α-1)*(A x).card < (B x).card := by
    have hn : (A x).Nonempty := by
      obtain ⟨y,hy,hxy⟩ := mem_image.mp hx
      exact ⟨y, mem_filter.mpr ⟨hy,hxy⟩⟩
    have hl : (A x).card ≤ (ball T W D).card := by
      apply card_le_card_of_injOn (fun y ↦ x⁻¹*y)
      · exact fun y hy ↦ hc x y (conn hy)
      exact fun _ _ _ _ he ↦ mul_left_cancel he
    exact hg.expands hi hn ((Nat.mul_le_mul_left _ (hl.trans (card_ball ..))).trans hm)
  have lower : (Fintype.card α-1)*U.card < (F.sigma B).card := by
    have sumA : ∑ x ∈ F, (A x).card = U.card := by
      dsimp only [A]
      rw [sum_card_fiberwise_eq_card_filter U F f, filter_true_of_mem]
      exact fun x hx ↦ mem_image_of_mem f hx
    rw [← sumA,Finset.mul_sum,card_sigma]
    exact sum_lt_sum_of_nonempty (un.image _) grow
  have inU {x y : G} (hy : y ∈ B x) : y ∈ U := by
    obtain ⟨z,hz,hzy⟩ := mem_hood.mp hy
    have hkz := (memU z).mp (mem_filter.mp hz).1
    apply (memU _).mpr
    rcases hzy with rfl|⟨i,rfl⟩
    · exact hkz
    exact K.mul_mem hkz (hk i)
  have same {x y z : G} (hx : z ∈ B x) (hy : z ∈ B y) (he : c x = c y) : x = y := by
    obtain ⟨u,hu,hu'⟩ := hood_dist hs hx
    obtain ⟨v,hv,hv'⟩ := hood_dist hs hy
    have hdist : u⁻¹*v ∈ ball T W r := by
      apply enlarge hr
      rw [two_mul]
      simpa only [mul_assoc,mul_inv_cancel_left] using mem_product hu' (mem_distance_symm hv')
    have heq : c u = c v := (conn hu).same.symm.trans (he.trans (conn hv).same)
    have hrep : f u = f v := rep_eq (Chain.step heq hdist)
    exact (mem_filter.mp hu).2.symm.trans (hrep.trans (mem_filter.mp hv).2)
  have upper : (F.sigma B).card ≤ ((univ : Finset (Fin q)) ×ˢ U).card := by
    apply card_le_card_of_injOn (fun z : Σ _ : G, G ↦ (c z.1,z.2))
    · exact fun z hz ↦ Finset.mem_product.mpr ⟨mem_univ _,inU (mem_sigma.mp hz).2⟩
    rintro ⟨x,u⟩ hx ⟨y,v⟩ hy he
    obtain ⟨hc',huv⟩ := Prod.mk.inj he
    change u = v at huv
    subst v
    exact Sigma.ext (same (mem_sigma.mp hx).2 (mem_sigma.mp hy).2 hc') (HEq.rfl)
  rw [card_product,card_univ,Fintype.card_fin] at upper
  have hh : Fintype.card α - 1 < q := Nat.lt_of_mul_lt_mul_right (lower.trans_le upper)
  omega

end Contour
