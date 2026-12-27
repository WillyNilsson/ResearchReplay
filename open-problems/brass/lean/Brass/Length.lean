import Brass.Chord
import Brass.Faces
import Brass.Layer

noncomputable section
namespace Brass
open Finset Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {A B C D : Rail E} {a : Chord A} {b : Chord B}
  {c : Chord C} {d : Chord D} {f g h : Form E}

theorem Duo.peak (ab : Duo A B) (fu : f A.u = 0) (fb : f (B.o-A.o) = 1)
    {x y : E} (ax : A.On x) (by' : B.On y) : f (y-x) = 1 := by
  rw [map_sub,ax.const fu,by'.const (ab.dir ▸ fu)]
  exact (map_sub f _ _).symm.trans fb

theorem Duo.level (ab : Duo A B) (hu : h A.u = 0) (hb : h B.o = h A.o)
    {x y : E} (ax : A.On x) (by' : B.On y) : h (y-x) = 0 := by
  rw [map_sub,ax.const hu,by'.const (ab.dir ▸ hu),hb,sub_self]

def Duo.rim (ab : Duo A B) (fu : f A.u = 0) (fb : f (B.o-A.o) = 1)
    (hu : h A.u = 0) (hb : h B.o = h A.o) (join : a.Joined b)
    (ha : 1 < a.len+b.len) : Rim A.u f h where
  x := b.q-a.p
  y := b.p-a.q
  x1 := join.rev _ _ b.last a.first
  y1 := join.rev _ _ b.first a.last
  top := ab.peak fu fb a.hp b.hq
  bot := ab.peak fu fb a.hq b.hp
  hx := ab.level hu hb a.hp b.hq
  hy := ab.level hu hb a.hq b.hp
  long := ⟨_,ha,by rw [Chord.ends ab.dir.symm,← ab.dir,add_comm b.len]⟩

theorem Duo.external (cd : Duo C D) (gv : g C.u = 0) (gd : g (D.o-C.o) = 1)
    (hg : Short g) (ac : a.Joined c) (ad : a.Joined d) :
    a.len * |g A.u| ≤ 1 := by
  have t := cd.peak gv gd c.hp d.hp
  have q := (hg _).trans_eq (ac _ _ a.last c.first)
  have p := (hg _).trans_eq (ac _ _ a.first c.first)
  have v := (hg _).trans_eq (ad.rev _ _ d.first a.first)
  have w := (hg _).trans_eq (ad.rev _ _ d.first a.last)
  rw [map_sub] at t q p v w
  have e : |g (a.q-a.p)| ≤ 1 := by
    rw [map_sub]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [a.diff,map_smul,smul_eq_mul,abs_mul,abs_of_pos a.pos] at e
  exact e

theorem Layers.limit (p : Layers A B C D) (dim : finrank ℝ E = 3)
    (ab : a.Joined b) (cd : c.Joined d) (ac : a.Joined c) (ad : a.Joined d)
    (ha : 1 < a.len) : c.len < 1 := by
  by_contra! hc
  by_cases par : Along A.u C.u
  · linarith [ac.par par]
  obtain ⟨h,_,hu,hv,hl,hr,he⟩ := p.height
  obtain ⟨f,hf,fu,fb⟩ := p.low.unit.eq
  obtain ⟨g,hg,gv,gd⟩ := p.high.unit.eq
  have kf : ∀ z, h z = 0 → f z = 0 → Along A.u z := by
    intro z hz fz
    exact kernel_along dim A.nz p.low.unit hu (by simp [hl])
      (show h (C.o-A.o)=1 by rwa [map_sub]) fu fb hz fz
  have kg : ∀ z, h z = 0 → g z = 0 → Along C.u z := by
    intro z hz gz
    exact kernel_along dim C.nz p.high.unit hv (by simp [hr])
      (show h (C.o-A.o)=1 by rwa [map_sub]) gv gd hz gz
  have ng : g A.u ≠ 0 := fun e => par ((kg _ hu e).symm A.nz)
  have nf : f C.u ≠ 0 := fun e => par (kf _ hv e)
  let a' := p.low.rim fu fb hu hl ab (by linarith [b.pos])
  let c' := p.high.rim gv gd hv hr cd (by linarith [d.pos])
  have t := a'.both c' A.unit C.unit hf hg ng nf kf kg
  have v := p.high.external gv gd hg ac ad
  nlinarith

end Brass
