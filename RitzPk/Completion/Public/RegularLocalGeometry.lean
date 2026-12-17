import RitzPk.Completion.Public.RegularBoundaryVolume
import RitzPk.Completion.Public.RegularSubdivisionCover
import RitzPk.Completion.Public.RegularReconstruction
import RitzPk.Completion.Geometry.LayerCount
import RitzPk.Completion.Geometry.FixedChartOrder

/-!
# From local boundary incidence and chart restrictions to reconstruction

On the final meshes only nonaffine cells need a lower size bound.
In particular, the inserted grading region is not made quasi-uniform.
The common bound for the boundary layer is chosen before the grading
parameters. The chart data omit every parent cover.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Metric Filter MeasureTheory
open RitzPk.Completion.Geometry
open scoped Topology Classical ENNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- The ambient displacement and the new charts are already computed.
Only the chart equations on the fine closed cells need be verified. -/
structure ChartRestrictions (M N : MappedMesh Ω) (f : E d → E d) where
  parent : Fin N.n → Fin M.n
  reference : Fin N.n → E d →ᵃ[ℝ] E d
  referenceInto : ∀ i, MapsTo (reference i) (N.T i).refCell (M.T (parent i)).refCell
  forwardIdentity : ∀ i, EqOn (N.T i).forward
    (f ∘ (M.T (parent i)).forward ∘ reference i) (N.T i).refCell

def ChartRestrictions.complete {M N : MappedMesh Ω} (e : E d ≃ₜ E d)
    (h : e '' (Ω : Set (E d)) = (Ω : Set (E d))) (hf : M.FaceToFace)
    (S : ChartRestrictions M N e) : TransportedMeshRefinement M N e :=
  TransportedMeshRefinement.ofForward (N := N) hf e h S.parent S.reference
    S.referenceInto S.forwardIdentity

/-- Sufficient local checks for the nonlinear construction. The boundary
fraction b is structural. It is only tested on genuinely curved cells,
and only at stages at which the count is required. -/
structure LocalReconstruction (R : FixedRealization Ω) (m : ℕ)
    {k : ℕ} {hd : 2 ≤ d} {C : StructuralConstants d Ω} {ell Λ ν : ℝ}
    (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
    (G : RegularGeometryConstants) (A b : ℝ) where
  mesh : ℕ → MappedMesh Ω
  stage : ∀ J, F.stage J = .mapped Ω (mesh J)
  compatible : ∀ J, (mesh J).FaceToFace ∧ (mesh J).CompatibleMaps ∧ (mesh J).BoundaryFitted
  normalized : NormalizedRegularMaps mesh m G
  vertex : ∀ J i, ¬ (mesh J).WholeMapAffine i →
    ∃ a : Fin (d+1), ((mesh J).T i).forward ((mesh J).vertices i a) ∈ frontier (Ω : Set (E d))
  size : ∀ J, 1 ≤ J → ∀ i, ¬ (mesh J).WholeMapAffine i →
    b*(mesh J).maxDiameter ≤ diam ((mesh J).T i).cell
  changeMap : ℕ → RegularChange Ω
  start : ChartRestrictions R.mesh (mesh 0) ((changeMap 0).home hd)
  step : ∀ J, ChartRestrictions (mesh J) (mesh (J+1))
    ((changeMap J).between (changeMap (J+1)) hd)
  positive : 0 < A
  transportBound : 12*A ≤ G.transport
  value : ∀ J x, ‖(changeMap J).displacement x‖ ≤
    A*(mesh J).maxDiameter*oldDerivativeModulus R (A*(mesh J).maxDiameter)
  lip : ∀ J x y, dist ((changeMap J).displacement x) ((changeMap J).displacement y) ≤
    A*oldDerivativeModulus R (A*(mesh J).maxDiameter)*dist x y

def RegularGeometryConstants.setLayer (G : RegularGeometryConstants) (L : ℝ) (hL : 0 < L) :
    RegularGeometryConstants := { G with layer := L, layer_pos := hL }

namespace LocalReconstruction
variable {m k : ℕ} {hd : 2 ≤ d} {C : StructuralConstants d Ω} {ell Λ ν A b : ℝ}
  {R : FixedRealization Ω} {F : StrongFamily Ω k hd .nonnegative C ell Λ ν}
  {G : RegularGeometryConstants} (X : LocalReconstruction R m F G A b)

structure Preserves (K : AffineRealizationReservoir R) : Prop where
  support : C.support ⊆ K.reservoir
  fixed : ∀ J x, x ∈ K.reservoir → (X.changeMap J).displacement x = 0

theorem near (J : ℕ) (i : Fin (X.mesh J).n) (hi : ¬ (X.mesh J).WholeMapAffine i)
    {x : E d} (hx : x ∈ ((X.mesh J).T i).cell) :
    ∃ z ∈ frontier (Ω : Set (E d)), dist x z ≤ diam ((X.mesh J).T i).cell := by
  obtain ⟨a,ha⟩ := X.vertex J i hi
  exact ⟨_,ha,dist_le_diam_of_mem ((X.mesh J).T i).compactCell.isBounded hx
    (FixedChart.physicalVertex_mem (X.mesh J) i a)⟩

theorem interior_affine : EventuallyAffineInterior X.mesh := by
  intro K hK hKΩ
  obtain ⟨r,hr,hball⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  have hlim : Tendsto (fun J => (X.mesh J).maxDiameter) atTop (𝓝 0) := by
    apply F.maximumTendsToZero.congr'
    filter_upwards [] with J
    change (F.stage J).maximum = _
    rw [X.stage]
    rfl
  filter_upwards [hlim.eventually (Iio_mem_nhds hr)] with J hJ i hi
  obtain ⟨x,hx,hKx⟩ := Set.nonempty_iff_ne_empty.mpr hi
  by_contra hn
  obtain ⟨z,hz,hdist⟩ := X.near J i hn hx
  have h : dist z x ≤ r := by
    rw [dist_comm]
    exact hdist.trans ((FixedChart.cell_diameter_bounds (X.mesh J) i).2.trans
      (show (X.mesh J).maxDiameter < r from hJ).le)
  rw [Ω.isOpen.frontier_eq] at hz
  exact hz.2 (hball (mem_cthickening_of_dist_le z x r K hKx h))

/-- All constants used for the layer are fixed before choosing a
grading pair or even a normalized geometry constant. -/
theorem layers (hd : 2 ≤ d) (R : FixedRealization Ω)
    (C : StructuralConstants d Ω) (hb : 0 < b) :
    ∃ L : ℝ, 0 < L ∧ ∀ {m k : ℕ} {ell Λ ν A : ℝ} {G : RegularGeometryConstants}
      {F : StrongFamily Ω k hd .nonnegative C ell Λ ν} (Y : LocalReconstruction R m F G A b),
      ∃ V : BoundaryLayerGeometry Y.mesh, V.constant ≤ L := by
  obtain ⟨B,hB,hvol⟩ := RegularBoundaryVolume.linear R
  obtain ⟨D,hD,hcount⟩ := layer_count hd hb C.shape_pos
  let L := max (D*B) B
  have hL : 0 < L := hB.trans_le (le_max_right _ _)
  refine ⟨L,hL,?_⟩
  intro m k ell Λ ν A G F Y
  have hpos (J : ℕ) := (FixedChart.diameters_pos (by omega : 0 < d) (Y.mesh J)).2
  have hv (J : ℕ) : (volume (⋃ i ∈ nonaffineCells (Y.mesh J), ((Y.mesh J).T i).cell)).toReal ≤
      B * (Y.mesh J).maxDiameter := by
    apply hvol _ (hpos J)
    · intro x hx
      obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hx
      rw [(Y.mesh J).cover]
      exact mem_iUnion.mpr ⟨i,hi⟩
    · intro x hx
      obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hx
      obtain ⟨z,hz,hxz⟩ := Y.near J i (Finset.mem_filter.mp hi).2 hxi
      exact ⟨z,hz,hxz.trans (FixedChart.cell_diameter_bounds (Y.mesh J) i).2⟩
  refine ⟨⟨L,hL,Y.vertex,?_,?_,?_,Y.interior_affine⟩,le_rfl⟩
  · intro J i hi x hx
    obtain ⟨z,hz,hxz⟩ := Y.near J i hi hx
    exact (infDist_le_dist_of_mem hz).trans hxz
  · intro J hJ
    have hs := F.shape J
    rw [Y.stage J] at hs
    have h := hcount (Y.mesh J) (nonaffineCells (Y.mesh J)) (hpos J)
      (fun i hi => Y.size J hJ i (Finset.mem_filter.mp hi).2) hs B (hv J)
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (hpos J).le _))
  · intro J _
    exact (hv J).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hpos J).le)

def complete {L : ℝ} (hL : 0 < L) (V : BoundaryLayerGeometry X.mesh) (hv : V.constant ≤ L) :
    ReconstructedStages R m F (G.setLayer L hL) A where
  mesh := X.mesh
  stage := X.stage
  compatible := X.compatible
  normalized := ⟨X.normalized.forwardRegular,X.normalized.inverseRegular,X.normalized.metric,
    X.normalized.jacobian,X.normalized.forwardBound,X.normalized.inverseBound⟩
  layer := V
  layerBound := hv
  changeMap := X.changeMap
  start := ChartRestrictions.complete ((X.changeMap 0).home hd)
    ((X.changeMap 0).image hd) R.faceToFace X.start
  step J := ChartRestrictions.complete ((X.changeMap J).between (X.changeMap (J+1)) hd)
    ((X.changeMap J).between_image (X.changeMap (J+1)) hd) (X.compatible J).1 (X.step J)
  positive := X.positive
  transportBound := X.transportBound
  value := X.value
  lip := X.lip

end LocalReconstruction
end RitzPk.Completion.Public
