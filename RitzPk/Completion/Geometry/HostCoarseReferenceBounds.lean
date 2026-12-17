import RitzPk.Completion.Geometry.HostCoarseReferenceGeometry
import RitzPk.Completion.Geometry.HostCoarseCoordinates
import RitzMain.Realization.UniformHostCollarCover

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar Set Metric
open scoped Classical BigOperators

variable {d : ℕ} {Q : TopologicalSpace.Opens (E d)}
local instance (priority := high) decEqHostBounds : DecidableEq (E d) := fun a b => Classical.propDecidable (a=b)

/-- A true contained ball is obtained from the full affine basis of the
actual top cell. The factor 16 leaves room for the later physical cutoff
and reserved bump after paying the class bi-Lipschitz constant. -/
theorem reference_topCell_inner_ball (R : BoundaryFittedMesh Q)
    (t : simplicialTopCells R.complex) :
    ∃ (c : E d) (ρ : ℝ), 0<ρ ∧
      closedBall c (16*ρ)⊆interior (simplicialTopCellHull R.complex t) := by
  have hne : (interior (simplicialTopCellHull R.complex t)).Nonempty := by
    change (interior (convexHull ℝ (t.val:Set (E d)))).Nonempty
    rw [← range_physicalTopCellBasis R.complex t]
    exact affineBasisHull_interior_nonempty _
  obtain ⟨c,hc⟩ := hne
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hc)
  refine ⟨c,r/32,div_pos hr (by norm_num),?_⟩
  intro x hx
  exact hball (hx.trans_lt (by linarith : 16*(r/32)<r))

/-- The inradius is obtained from the finite actual mesh, not from a
nominal assigned scale. The diameter and full physical shape are bounded
for the same complete top-cell set. -/
theorem fixed_coarse_reference_metrics (hd : 0<d) (R : BoundaryFittedMesh Q) :
    ∃ r D : ℝ, 0<r ∧ 0<D ∧
      (∀ t : simplicialTopCells R.complex,
        r≤physicalInradius (simplicialTopCellHull R.complex t) ∧
          diam (simplicialTopCellHull R.complex t)≤D) ∧
      R.ShapeBound (D/r) := by
  letI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  obtain ⟨r,D,N,hr,hD,hN,hcells⟩ := finiteComplexFamily_topCell_bounds
    (fun _ : Unit => R.complex) (fun _ => R.finite_faces)
  refine ⟨r,D,hr,hD,hcells (),?_⟩
  intro t
  have h := hcells () t
  have hrad : 0<physicalInradius (simplicialTopCellHull R.complex t) := hr.trans_le h.1
  refine ⟨hrad,?_⟩
  exact (div_le_div_of_nonneg_right h.2 hrad.le).trans
    (div_le_div_of_nonneg_left hD.le hr h.1)

/-- Only actual central vertex norms enter this fixed cap. -/
theorem fixed_central_vertex_cap (V : Finset (E d)) :
    ∃ B : ℝ, 0<B ∧ ∀ y∈V, ‖y‖≤B := by
  let B : ℝ := 1+∑ y∈V, ‖y‖
  have hs : 0≤∑ y∈V, ‖y‖ := Finset.sum_nonneg (fun y _ => norm_nonneg y)
  refine ⟨B,by dsimp only [B]; linarith,?_⟩
  intro y hy
  have h := Finset.single_le_sum (fun z _ => norm_nonneg z) hy
  dsimp only [B]
  linarith

/-- The minimum is the actual attained finite mesh minimum. This
positive quantity may later be charged against h³/s with h≤1 and s≥s₀. -/
theorem fixed_coarse_reference_minimum_pos (hd : 0<d)
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (R : BoundaryFittedMesh Q)
    (hQne : (Q:Set (E d)).Nonempty) : 0<R.minDiameter := by
  obtain ⟨a,κ,ha,hκ,hdiam,hshape⟩ := fixed_collar_minimum_shape hd b
    R.complex R.finite_faces
  obtain ⟨s,hs⟩ := (R.minDiameter_isLeast hQne).1
  have h := hdiam s.val s.property.1 s.property.2
  change a≤diam (simplicialTopCellHull R.complex s) at h
  dsimp only at hs
  rw [hs] at h
  exact ha.trans_le h

/-- All geometric inputs to the actual coarse-coordinate construction
are derived together from the fixed original reference mesh. No varying
host or canonical input occurs before these choices. The central cell
has exactly the twice-contracted original vertices, and every entire
incident cell lies in one fixed compact subset of Q. -/
theorem coarse_reference_data_exists (hd : 0<d)
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (B : BoundaryFittedMesh Q)
    (hQ : (Q:Set (E d))=interior (affineBasisHull b)) :
    ∃ (R : BoundaryFittedMesh Q) (t₀ : simplicialTopCells B.complex)
      (t : simplicialTopCells R.complex) (c : E d) (ρ r Bnode Dref : ℝ),
      0<ρ ∧ 0<r ∧ 0<Bnode ∧ 0<Dref ∧
      traceFaceSets R (frontier (Q:Set (E d)))=
        traceFaceSets B (frontier (Q:Set (E d))) ∧
      t.val=(t₀.val.image (coarseReferenceInner b).toAffineMap).image
        (coarseReferenceOuter b).toAffineMap ∧
      (∀ s : simplicialTopCells R.complex,
        ((s.val:Set (E d))∩(t.val:Set (E d))).Nonempty →
          simplicialTopCellHull R.complex s⊆(Q:Set (E d))) ∧
      centralReferenceStar R t.val⊆coarseReferenceInterior b ∧
      (∀ s : simplicialTopCells R.complex,
        r≤physicalInradius (simplicialTopCellHull R.complex s)) ∧
      (∀ y∈t.val, ‖y‖≤Bnode) ∧
      diam (closure (Q:Set (E d)))≤Dref ∧
      R.ShapeBound (Dref/r) ∧ 0<R.minDiameter ∧
      closedBall c (16*ρ)⊆interior (simplicialTopCellHull R.complex t) := by
  obtain ⟨R,t₀,t,htrace,ht,hstar⟩ := coarse_reference_mesh_exists hd b B hQ
  obtain ⟨c,ρ,hρ,hball⟩ := reference_topCell_inner_ball R t
  obtain ⟨r,D,hr,hD,hmetrics,hshape⟩ := fixed_coarse_reference_metrics hd R
  obtain ⟨Bnode,hBnode,hnodes⟩ := fixed_central_vertex_cap t.val
  let Dref : ℝ := max D (diam (closure (Q:Set (E d)))+1)
  have hDDref : D≤Dref := le_max_left _ _
  have hDref : 0<Dref := hD.trans_le hDDref
  have hQne : (Q:Set (E d)).Nonempty := by
    rw [hQ]
    exact affineBasisHull_interior_nonempty b
  refine ⟨R,t₀,t,c,ρ,r,Bnode,Dref,hρ,hr,hBnode,hDref,htrace,ht,?_,?_,
    (fun s => (hmetrics s).1),hnodes,?_,?_,
    fixed_coarse_reference_minimum_pos hd b R hQne,hball⟩
  · intro s hs
    exact (hstar s hs).trans (coarseReferenceInterior_inside b hQ)
  · intro x hx
    obtain ⟨s,hs⟩ := mem_iUnion.mp hx
    exact hstar s.val s.property hs
  · exact (by linarith : diam (closure (Q:Set (E d)))≤
      diam (closure (Q:Set (E d)))+1).trans (le_max_right _ _)
  · intro s
    exact ⟨(hshape s).1,(hshape s).2.trans
      (div_le_div_of_nonneg_right hDDref hr.le)⟩

end RitzPk.Completion.Geometry.Host
