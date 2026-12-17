import RitzPk.FixedV9Common
noncomputable section
set_option autoImplicit false
namespace RitzPk.DomainV5.FixedV09
open Completion Completion.Public RitzMain.Analysis.Sobolev Set Metric
open Completion.Public.PolynomialHistory.NodalImage
open scoped Classical
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem weaken {M : MappedMesh Ω} {a b : ℝ} (h : Canonical M a) (hle : a ≤ b) :
    Canonical M b := by
  have ha := h.1.1
  refine ⟨⟨ha.trans_le hle,?_⟩,h.2⟩
  intro i x hx y hy
  obtain ⟨hx',hy'⟩ := h.1.2 i x hx y hy
  exact ⟨le_trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left diam_nonneg ha hle) dist_nonneg) hx',
    hy'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle diam_nonneg) dist_nonneg)⟩

theorem uniform {I : Type*} [Fintype I] (hd : 2 ≤ d) (R : I → FixedRealization Ω)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ (C : StructuralConstants d Ω) (L : ℝ), 0 < L ∧
    ∀ i : I, ∀ ell Λ ν : ℝ, 0 < ell → 0 < Λ → 1 < ν →
      ∃ (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
        (X : FixedFamilyExtras (R i) k hd C ell Λ ν F),
        (∀ j, Canonical (X.mesh j) L) ∧ F.Exact ∧ F.LiteralSpaceNested ∧
        ∀ l, Monotone (fun j => (show Submodule ℝ (H01 Ω) from ((X.mesh j).pkStage l).V)) := by
  choose A B hb h using fun i => nested hd (R i) k hk
  let L := 1 + ∑ i, B i
  have ht := Finset.sum_nonneg (s := Finset.univ) (f := B) (fun i _ => (hb i).le)
  have hl : 0 < L := add_pos_of_pos_of_nonneg zero_lt_one ht
  have hle (i) : B i ≤ L :=
    (Finset.single_le_sum (f := B) (fun j _ => (hb j).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  obtain ⟨C,_,hc⟩ := StructuralConstants.exists_common A
  refine ⟨C,L,hl,?_⟩
  intro i ell Λ ν he hΛ hν
  obtain ⟨F,X,hm,_,hn,_,hmono,_⟩ := h i ell he Λ ν hΛ hν
  exact ⟨F.rebaseExact (hc i) X.exactDomain,X.rebase (hc i),
    fun j => weaken (hm j) (hle i),X.exactDomain,hn,hmono⟩

end RitzPk.DomainV5.FixedV09
