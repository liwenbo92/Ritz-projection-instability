import RitzPk.Completion.Geometry.InverseRepresentatives
import RitzPk.Completion.Geometry.HostNullTransport
import RitzPk.Completion.Public.RegularClosedFaces

/-!
# Cellwise data for the supplied-mesh theorem

Each closed reference simplex is in its own copy of the ambient vector
space. There is no ambient reference complex or global reference metric.
Overlap is imposed on the physical cells, and affine identifications
transport whole reference faces. We derive both metric inequalities from
the given regularity, the actual inverses and compactness.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set Completion Completion.Public
open scoped NNReal Topology
variable {d m : ℕ} {Ω : TopologicalSpace.Opens (E d)}

structure CellwisePresentation (Ω : TopologicalSpace.Opens (E d)) (m : ℕ) where
  mesh : MappedMesh Ω
  faceToFace : mesh.FaceToFace
  compatible : mesh.CompatibleMaps
  boundaryFitted : mesh.BoundaryFitted
  regularCell : ∀ i, RegularCellExtension (mesh.T i) 1
  boundaryRegular : ∀ i s,
    mesh.physicalFace i s ⊆ frontier (Ω : Set (E d)) →
      RegularFaceExtension (mesh.T i) (mesh.referenceFace i s) m

namespace CellwisePresentation

private theorem metric_on_compact {f : E d → E d} {V K : Set (E d)}
    (hK : IsCompact K) (hV : IsOpen V) (hv : K ⊆ V) (hf : ContDiffOn ℝ 1 f V) :
    ∃ L : ℝ≥0, LipschitzOnWith L f K := by
  have h : LocallyLipschitzOn K f := by
    intro x hx
    obtain ⟨L,U,hU,hL⟩ := (hf.contDiffAt (hV.mem_nhds (hv hx))).exists_lipschitzOnWith
    exact ⟨L,U,mem_nhdsWithin_of_mem_nhds hU,hL⟩
  exact h.exists_lipschitzOnWith_of_compact hK

theorem cell_metric (T : MappedCell d) (g : RegularCellExtension T 1) :
    ∃ L, ClosedCellBiLipschitz T L := by
  obtain ⟨D⟩ := Geometry.InversePatch.exists_reversible_on T (n := 1) le_rfl
    g.neighborhood_open g.contains g.regular g.nonsingular
  obtain ⟨L,hL⟩ := metric_on_compact (Geometry.Host.chart_ref_compact T)
    g.neighborhood_open g.contains g.regular
  obtain ⟨M,hM⟩ := metric_on_compact T.compactCell D.op D.contains D.regular
  let A := max 1 (max (L:ℝ) (M:ℝ))
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hL' : (L:ℝ) ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hM' : (M:ℝ) ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A,hA,?_⟩
  intro x hx y hy
  refine ⟨(div_le_iff₀' hA).mpr ?_,(hL.dist_le_mul x hx y hy).trans
    (mul_le_mul_of_nonneg_right hL' dist_nonneg)⟩
  have hi := hM.dist_le_mul _ (T.mapsForward hx) _ (T.mapsForward hy)
  rw [D.eqOn (T.mapsForward hx),D.eqOn (T.mapsForward hy),T.leftInverse hx,T.leftInverse hy] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right hM' dist_nonneg)

variable (P : CellwisePresentation Ω m)

def initial : FixedRealization Ω where
  mesh := P.mesh
  faceToFace := P.faceToFace
  compatible := P.compatible
  boundaryFitted := P.boundaryFitted
  chartBound := fun i => (cell_metric (P.mesh.T i) (P.regularCell i)).choose
  chartBiLipschitz := fun i => (cell_metric (P.mesh.T i) (P.regularCell i)).choose_spec

@[simp] theorem initial_mesh : P.initial.mesh = P.mesh := rfl

def faces : PolynomialHistory.ClosedFaces Ω m :=
  PolynomialHistory.ClosedFaces.ofBoundary P.initial P.boundaryRegular

@[simp] theorem faces_original : P.faces.realization = P.initial := rfl

/-- A supplied embedded mesh in the earlier interface retains every chart. -/
def ofEmbedded (R : BoundaryRegularRealization Ω m) : CellwisePresentation Ω m :=
  ⟨R.mesh, R.faceToFace, R.compatible, R.boundaryFitted, R.regularCell, R.boundaryRegular⟩

end CellwisePresentation
end RitzPk
