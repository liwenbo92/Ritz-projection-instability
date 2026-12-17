import RitzPk.SuppliedRegular
import RitzPk.Completion.Public.RegularHolderRule

/-!
# Hölder reconstruction with only C¹ supplied volume charts

The quantitative oscillation assumption is on the given boundary
extensions alone. The output includes the two normalized top seminorms.
Transport rates still depend on the original volume modulus.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set Filter Completion Completion.Public
open scoped Topology Distributions NNReal BigOperators
variable {d m k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {α : ℝ}

/-- Each boundary extension has a Hölder top derivative on the closed
reference face. Constants may depend on the face. -/
def CellwisePresentation.HolderTraces (P : CellwisePresentation Ω m) (α : ℝ) : Prop :=
  ∀ i s (h : P.mesh.physicalFace i s ⊆ frontier (Ω : Set (E d))),
    TopDerivativeHolder m α (P.boundaryRegular i s h).map (P.mesh.referenceFace i s)

namespace SuppliedHolder
open PolynomialHistory RegularPhysical RegularPhysical.Moving FilteredLift

theorem traces (P : CellwisePresentation Ω m) (h : P.HolderTraces α) :
    ∃ H : ℝ, 0 ≤ H ∧ FaceVariation P.faces α H := by
  have hi (i : Fin P.faces.count) :
      TopDerivativeHolder m α (P.faces.extension i).map
        (P.faces.realization.mesh.referenceFace (P.faces.cell i) (P.faces.face i)) := by
    have he : P.mesh.physicalFace (P.faces.cell i) (P.faces.face i) ⊆
        frontier (Ω : Set (E d)) := by
      exact (subset_iUnion (fun j =>
        P.faces.realization.mesh.physicalFace (P.faces.cell j) (P.faces.face j)) i).trans
        P.faces.cover.subset
    exact h (P.faces.cell i) (P.faces.face i) he
  unfold TopDerivativeHolder at hi
  choose C hC hdiff using hi
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro i
  constructor
  · intro x hx
    let u := P.faces.extension i
    exact u.regular.contDiffAt (u.neighborhood_open.mem_nhds (u.contains hx))
  · intro x hx y hy
    exact (hdiff i x hx y hy).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun l _ => hC l) (Finset.mem_univ i))
      (Real.rpow_nonneg dist_nonneg _))

/-- For order one the oscillation estimate replaces the higher-order
polynomial lifting step. The bound on orders two through one is vacuous. -/
theorem rule (hd : 0 < d) (hm : 1 ≤ m) (P : ClosedFaces Ω m)
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    (ha : 0 < α) (ha' : α ≤ 1) {H : ℝ} (hH : 0 ≤ H) (hf : FaceVariation P α H) :
    ∃ (Q : Property d) (B W : ℝ → ℝ), Rule P Q ∧ ∀ κ : ℝ, 0 < κ →
      0 ≤ B κ ∧ 0 ≤ W κ ∧ ∀ (S : Set (E d)) (f : E d → E d), Q κ S f →
        AllOrders m S (B κ) f ∧ Variation m S α (W κ) f := by
  by_cases h1 : m = 1
  · subst m
    have ho : ∀ i, Osc (P.realization.mesh.referenceFace (P.cell i) (P.face i))
        α H (P.extension i).map := by
      intro i
      refine ⟨fun x hx => ?_,fun x hx y hy => ?_⟩
      · simpa only [Nat.cast_one] using (hf i).reg x hx
      · rw [← first_difference_norm]
        exact (hf i).bound x hx y hy
    refine ⟨controlOsc P α H, fun _ => 0, fun κ => projectionOscCost P κ α H,
      osc_rule P reg hm ha ha' hH ho,?_⟩
    intro κ hκ
    refine ⟨le_rfl,projectionOscCost_nonneg P hκ ha hH,?_⟩
    intro S f h
    have he : Osc S α (projectionOscCost P κ α H) f := h
    refine ⟨fun r hr hrm => by omega,fun x hx => ?_,fun x hx y hy => ?_⟩
    · simpa only [Nat.cast_one] using he.reg x hx
    · rw [first_difference_norm]
      exact he.bound x hx y hy
  obtain ⟨B,W,hB,hW,h⟩ := holder_rule P hd (by omega) reg ha ha' hH hf
  exact ⟨_,B,W,h,fun κ _ => ⟨(hB κ).le,(hW κ).le,fun _ _ h => h⟩⟩

/-- Local direct output. No prescribed affine reservoir is needed. -/
theorem direct_local (hd : 2 ≤ d) (hm : 1 ≤ m) (P : CellwisePresentation Ω m)
    (ha : 0 < α) (ha' : α ≤ 1) (hf : P.HolderTraces α) (hk : 1 ≤ k) :
    ∃ a b : ℝ, 0 < b ∧ ∃ (G : RegularGeometryConstants) (C : StructuralConstants d Ω),
      ∀ ell : ℝ, 0 < ell → ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ F : StrongFamily Ω k hd .nonnegative C ell Λ ν,
        ∃ X : LocalReconstruction P.initial m F G a b,
          (∀ j, (X.mesh j).maxDiameter ≤ 1) ∧ Nonempty (NormalizedHolderMaps X.mesh m α G) := by
  obtain ⟨H,hH,ht⟩ := traces P hf
  obtain ⟨Q,B,W,hQ,hest⟩ := rule (by omega : 0 < d) hm P.faces P.regularCell ha ha' hH ht
  obtain ⟨a,b,κ,hA,hb,hκ,C,run⟩ := stages_of_rule hd hm P.regularCell hQ k hk
  obtain ⟨hB,hW,h⟩ := hest κ hκ
  obtain ⟨G,hG⟩ := holder_package hd hm hA hκ (bound_pos P.initial) hB ha ha' hW
  refine ⟨a,b,hb,G,C,?_⟩
  intro ell hell Λ ν hΛ hν
  obtain ⟨F,Y,hs,hbi,hraw⟩ := run ell hell Λ ν hΛ hν
  obtain ⟨U,X,_,_,hsize,hholder⟩ := hG Y hs hbi
    (fun j i r hr hrm => ((h _ _ (hraw j i)).1 r hr hrm).2)
    (fun j i => (h _ _ (hraw j i)).2.bound)
  exact ⟨U,X,hsize,hholder⟩

/-- On a prepared realization the identical lifting runs away from the
affine reservoir. The same data control the top derivatives and support. -/
theorem core_local (hd : 2 ≤ d) (hm : 1 ≤ m) (S : RegularRealization Ω m)
    (K : AffineRealizationReservoir S.toFixedRealization)
    (ha : 0 < α) (ha' : α ≤ 1)
    (hf : ∀ i, TopDerivativeHolder m α (S.mesh.T i).forward (S.mesh.T i).refCell)
    (hk : 1 ≤ k) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ (G : RegularGeometryConstants) (C : StructuralConstants d Ω),
      ∀ ell : ℝ, 0 < ell → ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ F : StrongFamily Ω k hd .nonnegative C ell Λ ν,
        ∃ X : LocalReconstruction S.toFixedRealization m F G a b,
          X.Preserves K ∧ (∀ j, (X.mesh j).maxDiameter ≤ 1) ∧
          Nonempty (NormalizedHolderMaps X.mesh m α G) := by
  let P := ClosedFaces.fromVolume S
  let reg (i : Fin S.mesh.n) := first_extension (S.regularCell i) hm
  obtain ⟨H,hH,ht⟩ := volume_variation S hf
  obtain ⟨Q,B,W,hQ,hest⟩ := rule (by omega : 0 < d) hm P reg ha ha' hH ht
  obtain ⟨a,b,κ,hA,hb,hκ,C,run⟩ := core_rule_stages hd hm P reg K k hk hQ
  obtain ⟨hB,hW,h⟩ := hest κ hκ
  obtain ⟨G,hG⟩ := holder_package hd hm hA hκ (bound_pos P.realization) hB ha ha' hW
  refine ⟨a,b,hA,hb,G,C,?_⟩
  intro ell hell Λ ν hΛ hν
  obtain ⟨F,Y,hK,⟨hs,hbi,hraw⟩,_⟩ := run ell hell Λ ν hΛ hν
  obtain ⟨U,X,hX,_,hsize,hholder⟩ := hG Y hs hbi
    (fun j i r hr hrm => ((h _ _ (hraw j i)).1 r hr hrm).2)
    (fun j i => (h _ _ (hraw j i)).2.bound)
  refine ⟨U,X,⟨hK.support,?_⟩,hsize,hholder⟩
  rw [hX]
  exact hK.fixed

end SuppliedHolder
end RitzPk
