import Kalton.Main

/-!
# Threshold exchange on countable index sets

We pass from double limits to strict threshold bounds. This form is
particularly convenient for products of different ultrafilters.
-/
noncomputable section
open Set Filter Topology
namespace Kalton

theorem bounded_limit {I : Type*} (F : Ultrafilter I) {g : I → ℝ} {M : ℝ}
    (h : ∀ i, g i ∈ Icc 0 M) : ∃ t ∈ Icc 0 M, Tendsto g F (𝓝 t) :=
  isCompact_Icc.ultrafilter_le_nhds (F.map g) (le_principal_iff.mpr
    (Filter.mem_map.mpr (mem_of_superset univ_mem (fun i _ ↦ h i))))

variable {A : Type*} {D : A → A → ℝ}

theorem StableU.swap_nat (h : StableU D) {u v : ℕ → A} {M r s : ℝ}
    (hb : ∀ i j, D (u i) (v j) ∈ Icc 0 M) {F G : Ultrafilter ℕ}
    (hr : ∀ᶠ i in F, ∀ᶠ j in G, D (u i) (v j) < r) (hs : r < s) :
    ∀ᶠ j in G, ∀ᶠ i in F, D (u i) (v j) < s := by
  choose x hx tx using fun j ↦ bounded_limit F (g := fun i ↦ D (u i) (v j)) (fun i ↦ hb i j)
  choose y hy ty using fun i ↦ bounded_limit G (g := fun j ↦ D (u i) (v j)) (hb i)
  obtain ⟨a, _, ta⟩ := bounded_limit G hx
  obtain ⟨b, _, tb⟩ := bounded_limit F hy
  have hM : BddAbove (range (fun p : ℕ × ℕ ↦ D (u p.1) (v p.2))) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨p,rfl⟩
    exact (hb _ _).2
  have he := h u v hM F G x y a b ⟨tx,ta,ty,tb⟩
  have hbr : b ≤ r := by
    apply le_of_tendsto tb
    filter_upwards [hr] with i hi
    exact le_of_tendsto (ty i) (hi.mono fun _ hh ↦ hh.le)
  have has : a < s := he ▸ hbr.trans_lt hs
  filter_upwards [ta.eventually_lt_const has] with j hj
  exact (tx j).eventually_lt_const hj

theorem StableU.swap_countable (h : StableU D) {I J : Type*} [Countable I] [Countable J]
    {u : I → A} {v : J → A} {M r s : ℝ}
    (hb : ∀ i j, D (u i) (v j) ∈ Icc 0 M) {F : Ultrafilter I} {G : Ultrafilter J}
    (hr : ∀ᶠ i in F, ∀ᶠ j in G, D (u i) (v j) < r) (hs : r < s) :
    ∀ᶠ j in G, ∀ᶠ i in F, D (u i) (v j) < s := by
  letI : Nonempty I := (Eventually.of_forall (f := (F : Filter I)) fun _ ↦ True.intro).exists.nonempty
  letI : Nonempty J := (Eventually.of_forall (f := (G : Filter J)) fun _ ↦ True.intro).exists.nonempty
  obtain ⟨e, he⟩ := exists_surjective_nat I
  obtain ⟨g, hg⟩ := exists_surjective_nat J
  let F' := F.map (Function.surjInv he)
  let G' := G.map (Function.surjInv hg)
  have h' : ∀ᶠ i in F', ∀ᶠ j in G', D (u (e i)) (v (g j)) < r := by
    simp only [F', G', Ultrafilter.coe_map, eventually_map, Function.surjInv_eq]
    exact hr
  have hh := h.swap_nat (u := u ∘ e) (v := v ∘ g) (fun i j ↦ hb (e i) (g j)) h' hs
  simpa only [F', G', Ultrafilter.coe_map, eventually_map, Function.comp_apply,
    Function.surjInv_eq] using hh

end Kalton
