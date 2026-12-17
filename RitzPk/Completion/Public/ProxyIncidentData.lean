import RitzPk.Completion.Public.BoundaryLayer
import RitzPk.Completion.Public.OneHostInterface
import RitzPk.Completion.Geometry.HeightApproximationData

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter Metric MeasureTheory
open RitzPk.Completion.Geometry
open scoped Topology ENNReal Classical

variable {d : ℕ} {Ω D : TopologicalSpace.Opens (E d)}

/-- Degree-free geometric output of the changing-map boundary-prism
construction.  None of these fields is an instability or density premise. -/
structure ProxyIncidentHierarchy (Ω : TopologicalSpace.Opens (E d)) where
  mesh : ℕ → MappedMesh Ω
  compatible : ∀ m, (mesh m).FaceToFace ∧ (mesh m).CompatibleMaps ∧ (mesh m).BoundaryFitted
  (a b shape : ℝ)
  a_pos : 0 < a
  b_pos : 0 < b
  shape_pos : 0 < shape
  sizes : ∀ m i, a*heightScale m ≤ Metric.diam ((mesh m).T i).cell ∧
    Metric.diam ((mesh m).T i).cell ≤ b*heightScale m
  shapes : ∀ m, (mesh m).ShapeBound shape
  normalized : ∃ L : ℝ, 0 < L ∧ ∀ m i,
    ∀ x ∈ ((mesh m).T i).refCell, ∀ y ∈ ((mesh m).T i).refCell,
      (Metric.diam ((mesh m).T i).cell/L)*dist x y ≤
        dist (((mesh m).T i).forward x) (((mesh m).T i).forward y) ∧
      dist (((mesh m).T i).forward x) (((mesh m).T i).forward y) ≤
        L*Metric.diam ((mesh m).T i).cell*dist x y
  layer : BoundaryLayerGeometry mesh
  reservoir : Set (E d)
  reservoirCompact : IsCompact reservoir
  reservoirInterior : (interior reservoir).Nonempty
  reservoirInside : reservoir ⊆ (Ω : Set (E d))
  affineReservoir : ∀ m i, (((mesh m).T i).cell ∩ reservoir).Nonempty →
    (mesh m).WholeMapAffine i

structure ProxyIncidentExtras (Q : ProxyIncidentHierarchy Ω) (k : ℕ) (hd : 2 ≤ d)
    (C : StructuralConstants d Ω) (ell Λ ν A : ℝ)
    (F : StrongFamily Ω k hd .nonnegative C ell Λ ν) where
  index : ℕ → ℕ
  cofinal : Tendsto index atTop atTop
  replace : ∀ J, OneHostReplacement (Q.mesh (index J))
  affineHost : ∀ J, (Q.mesh (index J)).WholeMapAffine (replace J).host
  interiorHost : ∀ J, Disjoint ((Q.mesh (index J)).T (replace J).host).cell
    (frontier (Ω : Set (E d)))
  stage : ∀ J, F.stage J = .mapped Ω (replace J).mesh
  layer : BoundaryLayerGeometry (fun J => (replace J).mesh)
  fixedLayerConstant : layer.constant ≤ A
  approximation : F.H01Approximation
  gradientConvergence : F.GradientConverges
  H01Convergence : F.H01Converges

end RitzPk.Completion.Public
