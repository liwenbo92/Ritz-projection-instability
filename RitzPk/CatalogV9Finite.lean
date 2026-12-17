import RitzPk.CatalogV9Raw
import RitzPk.CatalogV9Power
import RitzPk.Completion.Public.LipschitzCommonInput
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.CatalogV09
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Geometry Geometry.PersistentFixed Geometry.FixedChart PolynomialHistory.NodalImage
open scoped Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

variable {I : Type*} [Fintype I] (R : I → FixedRealization Ω)
  (index : ℕ → I) (S : ∀ i, RawSubdivision (R (index i)))

theorem approximation (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ)
    (hs : ∀ j, (S j).mesh.ShapeBound κ)
    (hf : Tendsto (fun j => (S j).mesh.maxDiameter) atTop (𝓝 0))
    (k : ℕ) (hk : 1 ≤ k) (u : H01 Ω) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ v : ((S j).mesh.pkStage k).V,
      ‖u-(show H01 Ω from v.val)‖ < ε := by
  choose n hn using fun i => raw_small hd (R i) hκ k hk u ε hε
  have he : ∀ᶠ j in atTop, ∀ i : I, (S j).mesh.maxDiameter ≤ 1/(n i+1 : ℝ) := by
    rw [Filter.eventually_all]
    intro i
    exact hf.eventually (ge_mem_nhds (by positivity))
  filter_upwards [he] with j hj
  exact hn (index j) (S j) (hs j) (hj _)

def back (V : FixedRealization Ω) (hd : 0 < d) {L : ℝ} (h : (normal V.mesh).MetricBounds L) :
    FixedRefinement (canonical V hd h) V.mesh where
  parent := id
  reference i := (toRaw V.mesh i).symm.toAffineMap
  referenceInto i x hx := ⟨x,hx,rfl⟩
  forwardIdentity i x _ := by
    change (V.mesh.T i).forward x =
      (V.mesh.T i).forward (toRaw V.mesh i ((toRaw V.mesh i).symm x))
    rw [AffineEquiv.apply_symm_apply]
  faceToFace := V.faceToFace
  compatible := V.compatible
  boundaryFitted := V.boundaryFitted

theorem finite_supply (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ)
    (hs : ∀ j, (S j).mesh.ShapeBound κ) :
    ∃ B : MappedCatalogue Ω, B.GloballyNormalized ∧
      ∀ j, (B.realization j).mesh = normal (S j).mesh ∧
        Nonempty (FixedRefinement (S j).realization (B.realization j).mesh) ∧
        Nonempty (FixedRefinement (B.realization j) (S j).mesh) ∧
        ∀ k, ((B.realization j).mesh.pkStage k).V = ((S j).mesh.pkStage k).V := by
  let L := 1 + ∑ i, commonChartBound (R i)
  have hl (i) : commonChartBound (R i) ≤ L :=
    (Finset.single_le_sum (f := fun i => commonChartBound (R i))
      (fun j _ => (commonChartBound_pos (R j)).le) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
  have hp := (commonChartBound_pos _).trans_le (hl (index 0))
  have hd' : 0 < d := by omega
  obtain ⟨K,hK,hb⟩ := normal_metric hd'
    (by positivity : 0 < 4*κ*L^2) hp
  have hnorm j : (normal (S j).mesh).MetricBounds K := by
    have ho := raw_bi _ (S j) (hl _)
    exact hb _ (reference_shape hd _ hκ hp (hs j) ho) ho
  let B : MappedCatalogue Ω := ⟨fun j => canonical (S j).realization hd' (hnorm j),
    κ,hκ,hs⟩
  refine ⟨B,⟨K,hK,hnorm⟩,?_⟩
  intro j
  let f := restrict_normal (S j).realization
  let g := back (S j).realization hd' (hnorm j)
  exact ⟨rfl,⟨f⟩,⟨g⟩,fun k => le_antisymm (g.fullSpace_le k) (f.fullSpace_le k)⟩

end RitzPk.Completion.Public.CatalogV09
