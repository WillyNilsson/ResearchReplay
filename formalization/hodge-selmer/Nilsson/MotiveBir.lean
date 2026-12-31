module

public import Nilsson.MotiveComposite

/-! Isomorphism in the additive quotient by positive-coniveau
factorizations. The two one-sided inverses can be corrected separately. -/
@[expose] public section
noncomputable section
namespace Nilsson.Motive
open CategoryTheory

variable {C D R : Type*} [Category C] [Category D] [Category R]
    [Preadditive C] [Preadditive D] [Preadditive R]
    {H : C ⥤ D} [H.Additive] [H.Full] {Q : D ⥤ R} [Q.Additive]
    {M N : C} {U : C → Prop}

def IsoMod (U : C → Prop) (M N : C) : Prop :=
  ∃ (f : M ⟶ N) (g : N ⟶ M), Mod U (f ≫ g) (𝟙 M) ∧ Mod U (g ≫ f) (𝟙 N)

omit [H.Full] in
theorem map_mod (kill : Kills H Q U) {f g : M ⟶ N} (h : Mod U f g) :
    Q.map (H.map f) = Q.map (H.map g) := by
  have he := kills H Q U kill h
  rwa [RowsZero,H.map_sub,Q.map_sub,sub_eq_zero] at he

theorem Cut.inverse (T : Cut H Q U) (nil : NilKernel H M) (x : M ⟶ M)
    (hx : Q.map (H.map x) = 𝟙 _) :
    ∃ b : M ⟶ M, Mod U (x ≫ b) (𝟙 M) ∧ Mod U (b ≫ x) (𝟙 M) := by
  let y := End.of (x - 𝟙 M)
  have he : RowsZero H Q y.asHom := by
    change Q.map (H.map (x - 𝟙 M)) = 0
    rw [H.map_sub,H.map_id,Q.map_sub,Q.map_id,hx,sub_self]
  obtain ⟨n,hn,hm⟩ := T.replace y he
  obtain ⟨u,hu⟩ := unit H nil (1+n) (by rw [map_add,map_one,hn,add_zero])
  have h : Mod U x u.val.asHom := by
    rw [hu,End.add_asHom,End.one_asHom,Mod,sub_add_eq_sub_sub]
    exact hm
  let b := (↑u⁻¹ : End M).asHom
  have hl : u.val.asHom ≫ b = 𝟙 M :=
    congrArg End.asHom (Units.inv_mul u)
  have hr : b ≫ u.val.asHom = 𝟙 M :=
    congrArg End.asHom (Units.mul_inv u)
  refine ⟨b,?_,?_⟩
  · rw [← hl]
    exact Mod.comp T.sums h (Mod.refl T.sums b)
  rw [← hr]
  exact Mod.comp T.sums (Mod.refl T.sums b) h

theorem iso_of_sided (s : Sums U) (f : M ⟶ N) (g h : N ⟶ M)
    (hl : Mod U (f ≫ g) (𝟙 M)) (hr : Mod U (h ≫ f) (𝟙 N)) :
    IsoMod U M N := by
  have h₁ := Mod.comp s (Mod.refl s h) hl
  have h₂ := Mod.comp s hr (Mod.refl s g)
  rw [Category.comp_id] at h₁
  rw [Category.id_comp,Category.assoc] at h₂
  have gh := Mod.trans s h₂.symm h₁
  exact ⟨f,g,hl,Mod.trans s (Mod.comp s gh (Mod.refl s f)) hr⟩

/-- Corollary bir. Fullness of Q here means that arrows on the complementary
Hodge pieces lift, as follows by splitting the coniveau summands. -/
theorem Cut.bir [Q.Full] (T : Cut H Q U) (nM : NilKernel H M) (nN : NilKernel H N) :
    IsoMod U M N ↔ Nonempty (Q.obj (H.obj M) ≅ Q.obj (H.obj N)) := by
  constructor
  · rintro ⟨f,g,h,h'⟩
    have e := map_mod T.kill h
    have e' := map_mod T.kill h'
    rw [H.map_comp,Q.map_comp,H.map_id,Q.map_id] at e e'
    exact ⟨⟨_,_,e,e'⟩⟩
  rintro ⟨e⟩
  let f := H.preimage (Q.preimage e.hom)
  let g := H.preimage (Q.preimage e.inv)
  obtain ⟨a,ha,_⟩ := T.inverse nM (f ≫ g) (by simp [f,g])
  obtain ⟨b,_,hb⟩ := T.inverse nN (g ≫ f) (by simp [f,g])
  exact iso_of_sided T.sums f (g ≫ a) (b ≫ g)
    (by rw [← Category.assoc]; exact ha) (by rw [Category.assoc]; exact hb)

end Nilsson.Motive
