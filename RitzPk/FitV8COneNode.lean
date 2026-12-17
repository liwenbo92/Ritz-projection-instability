import RitzPk.FitV8Finish
import RitzPk.Completion.Public.PolynomialC1Lift
import RitzPk.Completion.Public.PolynomialIntrinsicClock
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentFixed FaithfulLift Set Metric MeasureTheory Filter
open scoped Classical NNReal Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)} {U : FixedRealization Ω}

theorem Stage.small_position (Y : Stage U q) {b : ℝ≥0}
    (hs : ∀ x y, dist (Y.home x-x) (Y.home y-y) ≤ (b:ℝ) * dist x y)
    (x : E d) (hx : x ∈ closure (Ω : Set (E d))) :
    dist (Y.home x) x ≤ 2*(b:ℝ)*Y.mesh.maxDiameter := by
  rw [U.mesh.cover] at hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  let basis := CompatibleNodal.referenceBasis U.mesh i
  let a : BaryIndex d q := (massExponentEquiv d q).symm ⟨fun _ => 0,by simp⟩
  let ζ := latticeNode basis a
  have hζ : ζ ∈ (U.mesh.T i).refCell :=
    (CompatibleNodal.referenceBasis_hull U.mesh i).subset (latticeNode_mem basis Y.positive a)
  let z := (U.mesh.T i).forward ζ
  have hn : Y.home z = z := (Y.toMotion.chart i hζ).symm.trans (poly_node U.mesh Y.positive i a)
  have hsec := hs x z
  rw [hn,sub_self,dist_zero_right,← dist_eq_norm] at hsec
  have hz : z ∈ (U.mesh.T i).cell := (U.mesh.T i).mapsForward hζ
  have hl : dist x z ≤ (2:ℝ) * dist (Y.home x) (Y.home z) := by
    simpa using Y.invLip.dist_le_mul (Y.home x) (Y.home z)
  have hm : dist (Y.home x) (Y.home z) ≤ Y.mesh.maxDiameter :=
    (dist_le_diam_of_mem (Y.mesh.T i).compactCell.isBounded
      (show Y.home x ∈ (Y.mesh.T i).cell from ⟨_,hi,rfl⟩)
      (show Y.home z ∈ (Y.mesh.T i).cell from ⟨_,hz,rfl⟩)).trans
      (le_csSup Y.mesh.diameterValues_finite.bddAbove (mem_range_self i))
  exact hsec.trans ((mul_le_mul_of_nonneg_left (hl.trans
    (mul_le_mul_of_nonneg_left hm (by norm_num))) b.coe_nonneg).trans_eq (by ring))

end RitzPk.Completion.Public.PolynomialHistory.NodalImage
