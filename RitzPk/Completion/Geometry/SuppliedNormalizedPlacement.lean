import RitzPk.Completion.Geometry.SuppliedNormalizedPositive
import RitzPk.Completion.Geometry.HostLowShellAffineBounds

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.SuppliedNormalized
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Set MeasureTheory Metric SuppliedFamily
open scoped Classical ENNReal Distributions

variable {d k : ℕ} {Ω Q : TopologicalSpace.Opens (E d)}
  {B : BoundaryFittedMesh Q} {L : ℝ}

theorem affine_lipschitz_pair (e : E d≃ᵃ[ℝ]E d) {C : ℝ} (hC : 0<C)
    (he : ∀ x y,dist x y/C≤dist (e x) (e y) ∧ dist (e x) (e y)≤C*dist x y) :
    LipschitzWith ⟨C,hC.le⟩ e ∧ LipschitzWith ⟨C,hC.le⟩ e.symm := by
  constructor
  · exact LipschitzWith.of_dist_le_mul (fun x y => (he x y).2)
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have hi := (he (e.symm x) (e.symm y)).1
    simp only [AffineEquiv.apply_symm_apply] at hi
    change dist (e.symm x) (e.symm y) ≤ C * dist x y
    rw [mul_comm]
    exact (div_le_iff₀ hC).mp hi

theorem outer_reference_hull (H : OuterHostClass Q B L)
    (q : AffineBasis (Fin (d+1)) ℝ (E d))
    (hQ : (Q:Set (E d))=interior (affineBasisHull q)) :
    H.host.chart.refCell=affineBasisHull q := by
  rw [H.host.refEq,H.sameReference]
  exact referenceDomain_closure q Q hQ

section Actual
variable (R : FixedRealization Ω) (host : Fin R.mesh.n)
  (H : OuterHostClass Q B L) (F : BoundaryFittedMesh H.host.refDomain)
  (e : E d≃ᵃ[ℝ]E d) (href : e '' H.host.chart.refCell=(R.mesh.T host).refCell)
  (hd : 2≤d)
  (hmap : ∀ x,(R.mesh.T host).forward (e x)=
    SuppliedSimilarity.map 0 (diam (R.mesh.T host).cell) (H.host.chart.forward x))
  (hphysical : SuppliedSimilarity.map 0 (diam (R.mesh.T host).cell) ''
    (H.host.U:Set (E d))=interior (R.mesh.T host).cell)

include hd hphysical in
theorem direct_core_or_exterior
    (i : Fin (placedMesh R host H.host H.reference_interior F e href).n) :
    (∃ j,placedCoreIndex R host H.host H.reference_interior H.physicalInterior
      H.mapsInterior F e href j=i) ∨
      Disjoint ((placedMesh R host H.host H.reference_interior F e href).T i).cell
        (SuppliedSimilarity.imageOpen 0 (FixedChart.cell_diameter_pos (by omega) R.mesh host)
          H.host.U:Set (E d)) := by
  rcases FixedHost.index_cases R host
      (returnedReferenceMesh R host H.host H.reference_interior e href F) i with
    ⟨a,ha,rfl⟩ | ⟨s,rfl⟩
  · right
    rw [FixedHost.exterior_cell]
    change Disjoint (R.mesh.T a).cell
      (SuppliedSimilarity.map 0 (diam (R.mesh.T host).cell) '' (H.host.U:Set (E d)))
    rw [hphysical]
    exact original_exterior_disjoint_interior R host a ha
  · left
    obtain ⟨t,ht⟩ := (Host.referenceAffineTopCell_bijective e F).2 s
    refine ⟨(Host.subdivisionEnumeration F).symm t,?_⟩
    simp only [placedCoreIndex,Equiv.apply_symm_apply,ht]

def directPlacedCertificate {K : Set (E d)} {s C : ℝ} (hC : 0≤C)
    (P : PositiveStageCertificate
      ((Host.subdivisionMesh H.host F H.reference_interior H.physicalInterior H.mapsInterior).pkStage k)
      K s C)
    (hreact : ∀ v : FreeMappedProbe
      (Host.subdivisionMesh H.host F H.reference_interior H.physicalInterior H.mapsInterior)
      (fun _=>k),freeMappedSup v≠⊤ →
        |freeMappedPair v (P.dual.val:H01 H.host.U)|≤C*(freeMappedSup v).toReal) :
    SignedStageCertificate ((placedMesh R host H.host H.reference_interior F e href).pkStage k)
      (SuppliedSimilarity.map 0 (diam (R.mesh.T host).cell) '' K) s C :=
  SuppliedSimilarity.placedCertificate hd 0 (FixedChart.cell_diameter_pos (by omega) R.mesh host)
    (placedHost_inside R host H.host 0 (FixedChart.cell_diameter_pos (by omega) R.mesh host) hphysical)
    (Host.subdivisionMesh H.host F H.reference_interior H.physicalInterior H.mapsInterior)
    (placedMesh R host H.host H.reference_interior F e href)
    (placedCoreIndex R host H.host H.reference_interior H.physicalInterior H.mapsInterior F e href)
    (fun _=>e)
    (placedCore_reference R host H.host H.reference_interior H.physicalInterior H.mapsInterior F e href)
    (placedCore_forward R host H.host H.reference_interior H.physicalInterior H.mapsInterior
      F e href 0 (fun x _ => hmap x))
    (direct_core_or_exterior R host H F e href hd hphysical)
    k hC (SignedStageCertificate.ofPositive P) hreact

theorem directPlacedCertificate_positive {K : Set (E d)} {s C : ℝ} (hC : 0≤C)
    (P : PositiveStageCertificate
      ((Host.subdivisionMesh H.host F H.reference_interior H.physicalInterior H.mapsInterior).pkStage k)
      K s C)
    (hreact : ∀ v : FreeMappedProbe
      (Host.subdivisionMesh H.host F H.reference_interior H.physicalInterior H.mapsInterior)
      (fun _=>k),freeMappedSup v≠⊤ →
        |freeMappedPair v (P.dual.val:H01 H.host.U)|≤C*(freeMappedSup v).toReal) :
    ∀ x,0≤(directPlacedCertificate R host H F e href hd hmap hphysical hC P hreact).input x := by
  intro x
  change 0≤P.input (SuppliedSimilarity.inv 0 (diam (R.mesh.T host).cell) x)
  exact P.nonnegative _

theorem directPlacedCertificate_energy {K : Set (E d)} {s C : ℝ} (hC : 0≤C)
    (P : PositiveStageCertificate
      ((Host.subdivisionMesh H.host F H.reference_interior H.physicalInterior H.mapsInterior).pkStage k)
      K s C)
    (hreact : ∀ v : FreeMappedProbe
      (Host.subdivisionMesh H.host F H.reference_interior H.physicalInterior H.mapsInterior)
      (fun _=>k),freeMappedSup v≠⊤ →
        |freeMappedPair v (P.dual.val:H01 H.host.U)|≤C*(freeMappedSup v).toReal) :
    ‖H01_gradient Ω (H01_test Ω
      (directPlacedCertificate R host H F e href hd hmap hphysical hC P hreact).input)‖^2=
      (diam (R.mesh.T host).cell)^(d-2)*‖H01_gradient H.host.U (H01_test H.host.U P.input)‖^2 :=
  SuppliedSimilarity.placedCertificate_source_energy hd 0
    (FixedChart.cell_diameter_pos (by omega) R.mesh host)
    (placedHost_inside R host H.host 0 (FixedChart.cell_diameter_pos (by omega) R.mesh host) hphysical)
    (Host.subdivisionMesh H.host F H.reference_interior H.physicalInterior H.mapsInterior)
    (placedMesh R host H.host H.reference_interior F e href)
    (placedCoreIndex R host H.host H.reference_interior H.physicalInterior H.mapsInterior F e href)
    (fun _=>e)
    (placedCore_reference R host H.host H.reference_interior H.physicalInterior H.mapsInterior F e href)
    (placedCore_forward R host H.host H.reference_interior H.physicalInterior H.mapsInterior
      F e href 0 (fun x _ => hmap x))
    (direct_core_or_exterior R host H F e href hd hphysical)
    k hC (SignedStageCertificate.ofPositive P) hreact

end Actual

theorem replacement_minimum_local (hd : 0<d) (R : FixedRealization Ω)
    (host : Fin R.mesh.n) (N : BoundaryFittedMesh (FixedHost.referenceOpen R.mesh host))
    {L : ℝ} (hL : 0<L)
    (hmetric : ∀ x∈(R.mesh.T host).refCell,∀ y∈(R.mesh.T host).refCell,
      (diam (R.mesh.T host).cell/L)*dist x y≤
        dist ((R.mesh.T host).forward x) ((R.mesh.T host).forward y) ∧
      dist ((R.mesh.T host).forward x) ((R.mesh.T host).forward y)≤
        L*diam (R.mesh.T host).cell*dist x y) :
    min R.mesh.minDiameter (diam (R.mesh.T host).cell/L*N.minDiameter)≤
      (FixedHost.mesh R host N).minDiameter := by
  apply FixedHost.minimumLower R host N
  intro s
  have hh := FixedChart.cell_diameter_pos hd R.mesh host
  have hN := (N.minDiameter_isLeast (FixedHost.referenceOpen_nonempty R.mesh host)).2 ⟨s,rfl⟩
  have hdiam := NormalizedReference.image_diameter_bounds_of_two_constants (R.mesh.T host)
    (div_pos hh hL) (mul_pos hL hh) hmetric
    (FixedHost.referenceCarrier_subset R host N s) (simplicialTopCellHull_isCompact _ _)
  exact (mul_le_mul_of_nonneg_left hN (div_pos hh hL).le).trans hdiam.1

theorem replacement_shape_local (hd : 0<d) (R : FixedRealization Ω)
    (host : Fin R.mesh.n) (N : BoundaryFittedMesh (FixedHost.referenceOpen R.mesh host))
    {L κold κref : ℝ} (hL : 0<L) (hκref : 0<κref)
    (hmetric : ∀ x∈(R.mesh.T host).refCell,∀ y∈(R.mesh.T host).refCell,
      (diam (R.mesh.T host).cell/L)*dist x y≤
        dist ((R.mesh.T host).forward x) ((R.mesh.T host).forward y) ∧
      dist ((R.mesh.T host).forward x) ((R.mesh.T host).forward y)≤
        L*diam (R.mesh.T host).cell*dist x y)
    (hold : R.mesh.ShapeBound κold) (hreference : N.ShapeBound κref) :
    (FixedHost.mesh R host N).ShapeBound (max κold (2*L^2*κref)) := by
  intro j
  rcases FixedHost.index_cases R host N j with ⟨i,hi,rfl⟩ | ⟨s,rfl⟩
  · rw [FixedHost.exterior_cell]
    exact ⟨(hold i).1,(hold i).2.trans (le_max_left _ _)⟩
  · rw [FixedHost.inserted_cell]
    have hh := FixedChart.cell_diameter_pos hd R.mesh host
    have hne : (simplicialTopCellHull N.complex s).Nonempty := by
      obtain ⟨x,hx⟩ := N.complex.nonempty_of_mem_faces s.property.1
      exact ⟨x,subset_convexHull ℝ _ hx⟩
    have hb := NormalizedReference.image_shape_bound_of_two_constants hd R host
      (div_pos hh hL) (mul_pos hL hh) hκref hmetric
      (FixedHost.referenceCarrier_subset R host N s) (simplicialTopCellHull_isCompact _ _) hne
      (hreference s).1 (hreference s).2
    have he : (2*(L*diam (R.mesh.T host).cell)/(diam (R.mesh.T host).cell/L))*κref=
        2*L^2*κref := by field_simp [hL.ne',hh.ne'] <;> ring
    have hs : diam ((R.mesh.T host).forward '' simplicialTopCellHull N.complex s)/
        physicalInradius ((R.mesh.T host).forward '' simplicialTopCellHull N.complex s)≤
          2*L^2*κref := by simpa only [he] using hb.2
    exact ⟨hb.1,hs.trans (le_max_right _ _)⟩

end RitzPk.Completion.Geometry.SuppliedNormalized
