module

public import Nilsson.ShaKummerMain

/-! Reading the bit as an actual square test in a local field. The
decomposition subgroup and the embeddings are arithmetic inputs. -/

@[expose] public section
noncomputable section
namespace Nilsson.ShaBase

open scoped Classical

def squareBit {K : Type*} [Field K] (α : K) : F := if IsSquare α then 0 else 1

namespace Local
open Finset
open scoped Classical
attribute [local instance] Local.gg Local.ge Local.me Local.fe
variable {P C : Type*} [Fintype P] [AddCommGroup C] {ι : F →+ C}
  (J : Local P ι) {k L K Ω : Type*} [Field k] [Field L] [Field K] [Field Ω] [Algebra k L]

theorem frobenius_test (I : Set J.Γ) (σ : J.Γ) (fr : J.Frobenius I σ)
    (v : J.Γ → F) (hv : J.unramifiedChar I v) :
    v σ = 0 ↔ ∀ d, v d = 0 := by
  refine ⟨fun h d => ?_,fun h => h σ⟩
  obtain ⟨n,_,he⟩ := fr
  have ht (i : ℕ) : v (σ ^ i) = 0 := by
    induction i with
    | zero =>
      have hh := hv.1 σ 1
      rw [mul_one,h,zero_add] at hh
      rw [pow_zero,← hh]
    | succ i ih => rw [pow_succ,hv.1,ih,h,zero_add]
  rw [he v hv d,ht]

theorem square_test (I : Set J.Γ) (σ : J.Γ) (fr : J.Frobenius I σ)
    (v : J.Γ → F) (hv : J.unramifiedChar I v)
    (i : L →+* Ω) (j : K →+* Ω) (r : J.Γ →* Gal(L/k))
    (hf : ∀ w, i w ∈ Set.range j ↔ ∀ d, r d w = w)
    (hn : (-1 : L) ≠ 1) (w : L) (hw : w ≠ 0)
    (eig : ∀ d, r d w = Kummer.sign L (v d) * w) :
    ∃ α : K, j α = i (w ^ 2) ∧ v σ = squareBit α := by
  have hh (d : J.Γ) : r d (w ^ 2) = w ^ 2 := by
    rw [map_pow,eig,mul_pow,pow_two (Kummer.sign _ _),Kummer.sign_sq,one_mul]
  obtain ⟨α,hα⟩ := (hf _).mpr hh
  have hs : IsSquare α ↔ i w ∈ Set.range j := by
    constructor
    · rintro ⟨z,hz⟩
      rw [hz,map_mul,map_pow,← pow_two] at hα
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hα with h|h
      · exact ⟨z,h⟩
      exact ⟨-z,by rw [map_neg,h,neg_neg]⟩
    rintro ⟨z,hz⟩
    exact ⟨z,j.injective (by rw [hα,map_mul,hz,map_pow,pow_two])⟩
  have ht : IsSquare α ↔ v σ = 0 := by
    rw [hs,hf,J.frobenius_test I σ fr v hv]
    refine forall_congr' (fun d => ?_)
    rw [eig]
    constructor
    · intro he
      apply Kummer.sign_inj hn
      apply mul_right_cancel₀ hw
      rw [he,Kummer.sign_zero,one_mul]
    intro he
    rw [he,Kummer.sign_zero,one_mul]
  refine ⟨α,hα,?_⟩
  unfold squareBit
  split
  · exact ht.mp ‹_›
  exact (show ∀ c : F, c ≠ 0 → c = 1 by decide) _ (mt ht.mpr ‹_›)

end Local
end Nilsson.ShaBase
end
