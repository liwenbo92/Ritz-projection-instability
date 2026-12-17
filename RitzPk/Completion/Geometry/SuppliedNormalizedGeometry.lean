import RitzPk.Completion.Geometry.SuppliedFamilyPlacedGeometry
import RitzPk.Completion.Geometry.NormalizedReferenceGeometry
import RitzPk.Completion.Core.CoordinateNecessityNormalization

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.SuppliedNormalized
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric MeasureTheory
open SuppliedFamily
open scoped Classical ENNReal Topology

variable {d : ℕ} {Ω Q : TopologicalSpace.Opens (E d)}

/-- Dense images of reference interiors and the actual forward-interior
map prove regularity; no boundary-preservation theorem is assumed. -/
theorem original_cell_regular (R : FixedRealization Ω) (i : Fin R.mesh.n) :
    closure (interior (R.mesh.T i).cell)=(R.mesh.T i).cell := by
  apply Set.Subset.antisymm
  · exact closure_minimal interior_subset (R.mesh.T i).compactCell.isClosed
  · calc
      (R.mesh.T i).cell=closure ((R.mesh.T i).forward '' interior (R.mesh.T i).refCell) :=
        (SuppliedFamily.original_cell_closure_interior_image R.mesh i).symm
      _⊆closure (interior (R.mesh.T i).cell) := by
        apply closure_mono
        rintro _ ⟨x,hx,rfl⟩
        exact FixedChart.maps_referenceInterior R.mesh R.faceToFace R.boundaryFitted i hx

/-- The entire closed exterior cell misses the physical host interior.
Regularity of the exterior cell and AE-disjointness prove this exactly,
including physical boundary points. -/
theorem original_exterior_disjoint_interior (R : FixedRealization Ω)
    (host i : Fin R.mesh.n) (hi : i≠host) :
    Disjoint (R.mesh.T i).cell (interior (R.mesh.T host).cell) := by
  apply Set.disjoint_left.mpr
  intro x hxi hxh
  have hxcl : x∈closure (interior (R.mesh.T i).cell) :=
    (original_cell_regular R i).symm ▸ hxi
  have hmeet : (interior (R.mesh.T host).cell∩interior (R.mesh.T i).cell).Nonempty :=
    mem_closure_iff.mp hxcl _ isOpen_interior hxh
  have hpos := (isOpen_interior.inter isOpen_interior).measure_pos volume hmeet
  have hzero : volume (interior (R.mesh.T host).cell∩interior (R.mesh.T i).cell)=0 :=
    measure_mono_null (inter_subset_inter interior_subset interior_subset)
      (R.mesh.aeDisjoint hi.symm)
  exact hpos.ne' hzero

def normalizedByReference (T : MappedCell d) (e : E d≃ᵃ[ℝ]E d)
    (h : ℝ) (hh : 0<h) : MappedCell d :=
  physicalHomeomorphCell (Host.reparametrizeCell T e)
    (similarityHomeomorph (LinearIsometryEquiv.refl ℝ (E d)) 0 hh.ne').symm

theorem normalizedByReference_reference (T : MappedCell d)
    (e : E d≃ᵃ[ℝ]E d) {h : ℝ} (hh : 0<h) :
    e '' (normalizedByReference T e h hh).refCell=T.refCell := by
  change e '' (e.symm '' T.refCell)=T.refCell
  rw [image_image]
  simp only [AffineEquiv.apply_symm_apply,image_id']

theorem normalizedByReference_forward (T : MappedCell d)
    (e : E d≃ᵃ[ℝ]E d) {h : ℝ} (hh : 0<h) (x : E d) :
    SuppliedSimilarity.map 0 h ((normalizedByReference T e h hh).forward x)=T.forward (e x) :=
  similarityMap_inv (LinearIsometryEquiv.refl ℝ (E d)) 0 hh.ne' _

theorem normalizedByReference_cell (T : MappedCell d)
    (e : E d≃ᵃ[ℝ]E d) {h : ℝ} (hh : 0<h) :
    SuppliedSimilarity.map 0 h '' (normalizedByReference T e h hh).cell=T.cell := by
  change similarityMap (LinearIsometryEquiv.refl ℝ (E d)) 0 h ''
    (similarityInv (LinearIsometryEquiv.refl ℝ (E d)) 0 h '' T.cell)=T.cell
  rw [image_image]
  simp only [similarityMap_inv _ _ hh.ne',image_id']

theorem normalizedByReference_interior (T : MappedCell d)
    (e : E d≃ᵃ[ℝ]E d) {h : ℝ} (hh : 0<h) :
    SuppliedSimilarity.map 0 h '' interior (normalizedByReference T e h hh).cell=
      interior T.cell := by
  erw [(similarityHomeomorph (LinearIsometryEquiv.refl ℝ (E d)) 0 hh.ne').image_interior,
    normalizedByReference_cell T e hh]

theorem normalizedByReference_regular (T : MappedCell d)
    (e : E d≃ᵃ[ℝ]E d) {h : ℝ} (hh : 0<h)
    (hregular : closure (interior T.cell)=T.cell) :
    closure (interior (normalizedByReference T e h hh).cell)=
      (normalizedByReference T e h hh).cell := by
  let A := (similarityHomeomorph (LinearIsometryEquiv.refl ℝ (E d)) 0 hh.ne').symm
  change closure (interior (A '' T.cell))=A '' T.cell
  rw [← A.image_interior,← A.image_closure,hregular]

theorem normalizedByReference_mapsInterior (T : MappedCell d)
    (e : E d≃ᵃ[ℝ]E d) {h : ℝ} (hh : 0<h)
    (hF : MapsTo T.forward (interior T.refCell) (interior T.cell)) :
    MapsTo (normalizedByReference T e h hh).forward
      (interior (normalizedByReference T e h hh).refCell)
      (interior (normalizedByReference T e h hh).cell) := by
  let A := (similarityHomeomorph (LinearIsometryEquiv.refl ℝ (E d)) 0 hh.ne').symm
  intro x hx
  have href : e x∈interior T.refCell := by
    have he : e '' interior (normalizedByReference T e h hh).refCell=interior T.refCell := by
      erw [e.toHomeomorphOfFiniteDimensional.image_interior,normalizedByReference_reference T e hh]
    exact he ▸ Set.mem_image_of_mem e hx
  change A (T.forward (e x))∈interior (A '' T.cell)
  rw [← A.image_interior]
  exact Set.mem_image_of_mem A (hF href)

theorem normalizedByReference_distance (T : MappedCell d)
    (e : E d≃ᵃ[ℝ]E d) {h : ℝ} (hh : 0<h) (x y : E d) :
    dist ((normalizedByReference T e h hh).forward x)
        ((normalizedByReference T e h hh).forward y)=
      h⁻¹*dist (T.forward (e x)) (T.forward (e y)) := by
  change dist (h⁻¹ • (T.forward (e x)-0)) (h⁻¹ • (T.forward (e y)-0))=_
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh),
    dist_eq_norm]
  simp only [sub_zero]

theorem normalizedByReference_biLipschitz (T : MappedCell d)
    (e : E d≃ᵃ[ℝ]E d) {h L C : ℝ} (hh : 0<h) (hL : 0<L) (hC : 0<C)
    (hmetric : ∀ x∈T.refCell,∀ y∈T.refCell,
      (h/L)*dist x y≤dist (T.forward x) (T.forward y) ∧
      dist (T.forward x) (T.forward y)≤L*h*dist x y)
    (he : ∀ x y,dist x y/C≤dist (e x) (e y) ∧ dist (e x) (e y)≤C*dist x y) :
    ClosedCellBiLipschitz (normalizedByReference T e h hh) (L*C) := by
  refine ⟨mul_pos hL hC,?_⟩
  intro x hx y hy
  have hxA := (Host.reparametrizeCell_parent T e).1.mapsTo hx
  have hyA := (Host.reparametrizeCell_parent T e).1.mapsTo hy
  have hb := hmetric _ hxA _ hyA
  simp only [normalizedByReference_distance]
  constructor
  · calc
      dist x y/(L*C)=h⁻¹*((h/L)*(dist x y/C)) := by
        field_simp [hL.ne',hC.ne',hh.ne'] <;> ring
      _≤h⁻¹*((h/L)*dist (e x) (e y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he x y).1
          (div_pos hh hL).le) (inv_pos.mpr hh).le
      _≤_ := mul_le_mul_of_nonneg_left hb.1 (inv_pos.mpr hh).le
  · calc
      _≤h⁻¹*(L*h*dist (e x) (e y)) :=
        mul_le_mul_of_nonneg_left hb.2 (inv_pos.mpr hh).le
      _≤h⁻¹*(L*h*(C*dist x y)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (he x y).2 (mul_pos hL hh).le) (inv_pos.mpr hh).le
      _=(L*C)*dist x y := by field_simp [hh.ne'] <;> ring

/-- Constructed outer chart data. The missing inverse-interior field is
intentional; it is proved only after taking a strict inner core. -/
structure OuterHostClass (Q : TopologicalSpace.Opens (E d))
    (B : BoundaryFittedMesh Q) (L : ℝ) where
  host : NormalizedHost d
  sameReference : host.refDomain=Q
  sameBoundaryMesh : HEq host.referenceMesh B
  referenceInterior : (Q:Set (E d))=interior host.chart.refCell
  physicalInterior : (host.U:Set (E d))=interior host.chart.cell
  mapsInterior : MapsTo host.chart.forward (interior host.chart.refCell) (interior host.chart.cell)
  metricBound : host.L≤L

theorem OuterHostClass.reference_interior {B : BoundaryFittedMesh Q} {L : ℝ}
    (H : OuterHostClass Q B L) :
    (H.host.refDomain:Set (E d))=interior H.host.chart.refCell := by
  rw [H.sameReference]
  exact H.referenceInterior

def OuterHostClass.strictSignedHost {B : BoundaryFittedMesh Q} {L : ℝ}
    (H : OuterHostClass Q B L) (p : E d) (hp : p∈(Q:Set (E d)))
    (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1) : SignedHostClass Q B (L/δ) := by
  let hpH : p∈interior H.host.chart.refCell := H.referenceInterior ▸ hp
  let A := Host.innerHomothety p δ hδ
  let hA := Host.innerHomothety_inside H.host hpH hδ hδ1
  let Hc := Host.contractedHost H.host H.reference_interior H.mapsInterior p hpH δ hδ hδ1
  refine {
    host := Hc
    sameReference := H.sameReference
    sameBoundaryMesh := H.sameBoundaryMesh
    referenceInterior := H.referenceInterior
    physicalInterior := Host.affineCoreCell_interior H.host H.reference_interior H.mapsInterior A hA
    mapsInterior := ?_
    mapsInverseInterior := ?_
    metricBound := Host.contractedHost_metric_bound H.host H.reference_interior H.mapsInterior p hpH δ hδ hδ1 H.metricBound }
  · intro x hx
    exact Host.affineCore_mapsInterior H.host H.reference_interior H.mapsInterior A hA
      (H.sameReference.symm ▸ hx)
  · intro x hx
    exact H.sameReference ▸
      Host.affineCore_mapsInverseInterior H.host H.reference_interior H.mapsInterior A hA hx

/-- Uniform reference change and outer normalization before the named
original host, its physical diameter, and every later canonical depth. -/
theorem exists_original_normalized_hosts (hd : 0<d)
    (q : AffineBasis (Fin (d+1)) ℝ (E d)) (Q : TopologicalSpace.Opens (E d))
    (B : BoundaryFittedMesh Q) (hQ : (Q:Set (E d))=interior (affineBasisHull q))
    (L κ : ℝ) (hL : 0<L) (hκ : 0<κ) :
    ∃ C Lhost : ℝ,0<C ∧ 1≤Lhost ∧
      ∀ (D : TopologicalSpace.Opens (E d)) (R : FixedRealization D) (host : Fin R.mesh.n),
      (∀ x∈(R.mesh.T host).refCell,∀ y∈(R.mesh.T host).refCell,
        (diam (R.mesh.T host).cell/L)*dist x y≤
          dist ((R.mesh.T host).forward x) ((R.mesh.T host).forward y) ∧
        dist ((R.mesh.T host).forward x) ((R.mesh.T host).forward y)≤
          L*diam (R.mesh.T host).cell*dist x y) →
      0<physicalInradius (R.mesh.T host).cell →
      diam (R.mesh.T host).cell/physicalInradius (R.mesh.T host).cell≤κ →
      ∃ H : OuterHostClass Q B Lhost,∃ e : E d≃ᵃ[ℝ]E d,
        (∀ x y,dist x y/C≤dist (e x) (e y) ∧ dist (e x) (e y)≤C*dist x y) ∧
        e '' H.host.chart.refCell=(R.mesh.T host).refCell ∧
        (∀ x,(R.mesh.T host).forward (e x)=
          SuppliedSimilarity.map 0 (diam (R.mesh.T host).cell) (H.host.chart.forward x)) ∧
        SuppliedSimilarity.map 0 (diam (R.mesh.T host).cell) '' (H.host.U:Set (E d))=
          interior (R.mesh.T host).cell := by
  obtain ⟨r,hr,hreference⟩ := NormalizedReference.exists_reference_geometry_of_normalized_shape
    hd L κ hL hκ
  obtain ⟨A,hA,hbasis⟩ := CoordinateNecessity.exists_reference_basis_uniform_bounds hd q hr hL
  let C : ℝ := A*L+A/(2*r)+1
  have hC : 0<C := by dsimp only [C]; positivity
  let Lhost : ℝ := max 1 (L*C)
  refine ⟨C,Lhost,hC,le_max_left _ _,?_⟩
  intro D R host hmetric hin hshape
  have hgeom := hreference D R.mesh host hmetric hin hshape
  let b := FixedChart.referenceBasis R.mesh host
  let e := AffineSimplexNormalization.basisEquiv q b
  have hb : affineBasisHull b=(R.mesh.T host).refCell := FixedChart.referenceBasis_hull R.mesh host
  obtain ⟨he,hei⟩ := hbasis b (by rw [hb]; exact hgeom.1)
    (by rw [hb]; exact hgeom.2.1)
  have hchange : ∀ x y,dist x y/C≤dist (e x) (e y) ∧ dist (e x) (e y)≤C*dist x y := by
    intro x y
    have hGpos : 0<A/(2*r) := div_pos hA (by positivity)
    have hAL : A*L≤C := by dsimp only [C]; linarith
    have hG : A/(2*r)≤C := by dsimp only [C]; nlinarith [mul_pos hA hL]
    constructor
    · apply (div_le_iff₀ hC).mpr
      have hi := hei (e x) (e y)
      erw [e.symm_apply_apply x,e.symm_apply_apply y] at hi
      exact hi.trans (by simpa only [mul_comm] using! mul_le_mul_of_nonneg_right hG (dist_nonneg (x := e x) (y := e y)))
    · exact (he x y).trans (mul_le_mul_of_nonneg_right hAL dist_nonneg)
  let h := diam (R.mesh.T host).cell
  have hh : 0<h := FixedChart.cell_diameter_pos hd R.mesh host
  let T := normalizedByReference (R.mesh.T host) e h hh
  have hRef : T.refCell=affineBasisHull q := by
    change e.symm '' (R.mesh.T host).refCell=affineBasisHull q
    rw [← hb,← AffineSimplexNormalization.basisEquiv_image q b,image_image]
    have heq : (fun x => e.symm (AffineSimplexNormalization.basisEquiv q b x)) = id := funext e.symm_apply_apply
    rw [heq,image_id]
  have hF := normalizedByReference_mapsInterior (R.mesh.T host) e hh
    (FixedChart.maps_referenceInterior R.mesh R.faceToFace R.boundaryFitted host)
  have hLip := normalizedByReference_biLipschitz (R.mesh.T host) e hh hL hC hmetric hchange
  let H : NormalizedHost d := {
    U := ⟨interior T.cell,isOpen_interior⟩
    refDomain := Q
    referenceMesh := B
    chart := T
    refVertices := q
    refIndependent := q.ind
    refSimplex := hRef
    refEq := hRef.trans (referenceDomain_closure q Q hQ).symm
    physEq := (normalizedByReference_regular (R.mesh.T host) e hh (original_cell_regular R host)).symm
    L := Lhost
    Lpos := zero_lt_one.trans_le (le_max_left _ _)
    biLip := by
      intro x hx y hy
      exact ⟨(div_le_div_of_nonneg_left dist_nonneg (mul_pos hL hC)
          (le_max_right 1 (L*C))).trans (hLip.2 x hx y hy).1,
        (hLip.2 x hx y hy).2.trans
          (mul_le_mul_of_nonneg_right (le_max_right 1 (L*C)) dist_nonneg)⟩ }
  let O : OuterHostClass Q B Lhost := {
    host := H
    sameReference := rfl
    sameBoundaryMesh := HEq.rfl
    referenceInterior := by rw [hRef]; exact hQ
    physicalInterior := rfl
    mapsInterior := hF
    metricBound := le_rfl }
  refine ⟨O,e,hchange,normalizedByReference_reference _ _ hh,?_,?_⟩
  · intro x
    exact (normalizedByReference_forward _ _ hh x).symm
  · exact normalizedByReference_interior _ _ hh

end RitzPk.Completion.Geometry.SuppliedNormalized
