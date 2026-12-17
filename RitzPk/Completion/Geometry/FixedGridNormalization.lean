import RitzPk.Completion.Geometry.FixedGridConformity
import RitzPk.Completion.Geometry.FixedGridBounds
import RitzPk.Completion.Core.AffineSimplexNormalization

/-!
# Actual canonical-reference parametrizations of the fixed-map grids

Every physical cell is unchanged. Its small original-coordinate reference
simplex is reparametrized from one fixed canonical simplex by an actual
affine equivalence. All face maps are conjugated by those actual affine
equivalences, and the original nonlinear forward map is composed with
the same parent reference map. Uniform reference shape gives uniform
normalization by each actual physical diameter.

This constructs the original complete FixedRefinement at each resolution.
It does not supply cross-resolution nesting or H01 approximation.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.FixedGrid
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement Set Metric
open FixedChart
open scoped Classical

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

def canonicalBasis (d : ℕ) : AffineBasis (Fin (d+1)) ℝ (E d) :=
  AffineSimplexNormalization.referenceBasis d

def normalizingEquiv (M : MappedMesh D) (N : ℕ) (hN : 0 < N) (a : Index M N hN) :
    E d ≃ᵃ[ℝ] E d :=
  AffineSimplexNormalization.basisEquiv (canonicalBasis d) (fineBasis M N hN a)

theorem normalizingEquiv_vertex (M : MappedMesh D) (N : ℕ) (hN : 0 < N)
    (a : Index M N hN) (i : Fin (d+1)) :
    normalizingEquiv M N hN a (canonicalBasis d i) = fineBasis M N hN a i :=
  AffineSimplexNormalization.basisEquiv_vertex _ _ _

theorem normalizingEquiv_hull (M : MappedMesh D) (N : ℕ) (hN : 0 < N) (a : Index M N hN) :
    normalizingEquiv M N hN a '' affineBasisHull (canonicalBasis d) = carrier M N hN a :=
  (AffineSimplexNormalization.basisEquiv_image _ _).trans (fineBasis_hull M N hN a)

def normalCell (M : MappedMesh D) (N : ℕ) (hN : 0 < N) (a : Index M N hN) : MappedCell d :=
  Host.reparametrizeCell (cell M N hN a) (normalizingEquiv M N hN a)

theorem normalCell_reference (M : MappedMesh D) (N : ℕ) (hN : 0 < N) (a : Index M N hN) :
    (normalCell M N hN a).refCell = affineBasisHull (canonicalBasis d) := by
  change (normalizingEquiv M N hN a).symm '' carrier M N hN a = _
  rw [← normalizingEquiv_hull, image_image]
  simp only [AffineEquiv.symm_apply_apply, image_id']

/-- Actual MappedMesh with canonical references and exactly the same
physical cells, interiors, cover and AE partition as rawMesh. -/
def normalMesh (R : FixedRealization D) (N : ℕ) (hN : 0 < N) : MappedMesh D where
  n := (rawMesh R N hN).n
  nPos := (rawMesh R N hN).nPos
  bounded := R.mesh.bounded
  T i := normalCell R.mesh N hN ((enumeration R.mesh N hN).symm i)
  vertices _ := canonicalBasis d
  independent _ := (canonicalBasis d).ind
  refSimplex := fun i => normalCell_reference R.mesh N hN _
  interiorsFit := (rawMesh R N hN).interiorsFit
  interiorsNonempty := (rawMesh R N hN).interiorsNonempty
  cover := (rawMesh R N hN).cover
  aeDisjoint := (rawMesh R N hN).aeDisjoint

theorem normalMesh_cell (R : FixedRealization D) (N : ℕ) (hN : 0 < N)
    (i : Fin (normalMesh R N hN).n) :
    ((normalMesh R N hN).T i).cell = ((rawMesh R N hN).T i).cell := rfl

theorem normalMesh_extrema (R : FixedRealization D) (N : ℕ) (hN : 0 < N) :
    (normalMesh R N hN).minDiameter = (rawMesh R N hN).minDiameter ∧
    (normalMesh R N hN).maxDiameter = (rawMesh R N hN).maxDiameter := ⟨rfl, rfl⟩

theorem normalMesh_face_image (R : FixedRealization D) (N : ℕ) (hN : 0 < N)
    (i : Fin (normalMesh R N hN).n) (s : Finset (Fin (d+1))) :
    normalizingEquiv R.mesh N hN ((enumeration R.mesh N hN).symm i) ''
      (normalMesh R N hN).referenceFace i s = (rawMesh R N hN).referenceFace i s := by
  let a := (enumeration R.mesh N hN).symm i
  change (normalizingEquiv R.mesh N hN a).toAffineMap ''
    convexHull ℝ (canonicalBasis d '' (s : Set (Fin (d+1)))) =
      convexHull ℝ (fineBasis R.mesh N hN a '' (s : Set (Fin (d+1))))
  rw [(normalizingEquiv R.mesh N hN a).toAffineMap.image_convexHull, image_image]
  congr 1
  congr 1
  exact funext (normalizingEquiv_vertex R.mesh N hN a)

theorem normalMesh_face_bijOn (R : FixedRealization D) (N : ℕ) (hN : 0 < N)
    (i : Fin (normalMesh R N hN).n) (s : Finset (Fin (d+1))) :
    BijOn (normalizingEquiv R.mesh N hN ((enumeration R.mesh N hN).symm i))
      ((normalMesh R N hN).referenceFace i s) ((rawMesh R N hN).referenceFace i s) := by
  let A := normalizingEquiv R.mesh N hN ((enumeration R.mesh N hN).symm i)
  have he := normalMesh_face_image R N hN i s
  refine ⟨?_, A.injective.injOn, ?_⟩
  · intro x hx
    rw [← he]
    exact mem_image_of_mem A hx
  · intro x hx
    rw [← he] at hx
    exact hx

theorem normalMesh_physicalFace (R : FixedRealization D) (N : ℕ) (hN : 0 < N)
    (i : Fin (normalMesh R N hN).n) (s : Finset (Fin (d+1))) :
    (normalMesh R N hN).physicalFace i s = (rawMesh R N hN).physicalFace i s := by
  rw [MappedMesh.physicalFace, MappedMesh.physicalFace, ← normalMesh_face_image R N hN i s,
    image_image]
  rfl

theorem normal_faceToFace (R : FixedRealization D) (N : ℕ) (hN : 0 < N) :
    (normalMesh R N hN).FaceToFace := by
  intro i j hij
  obtain ⟨s, t, hs, ht⟩ := raw_faceToFace R N hN i j hij
  exact ⟨s, t, by simpa only [normalMesh_physicalFace, normalMesh_cell] using hs,
    by simpa only [normalMesh_physicalFace, normalMesh_cell] using ht⟩

theorem normal_compatibleMaps (R : FixedRealization D) (N : ℕ) (hN : 0 < N) :
    (normalMesh R N hN).CompatibleMaps := by
  intro i j hij s t hs ht
  have hs' := hs
  have ht' := ht
  simp only [normalMesh_physicalFace, normalMesh_cell] at hs' ht'
  obtain ⟨B, hB, hmap⟩ := raw_compatibleMaps R N hN i j hij s t hs' ht'
  let A := normalizingEquiv R.mesh N hN ((enumeration R.mesh N hN).symm i)
  let C := normalizingEquiv R.mesh N hN ((enumeration R.mesh N hN).symm j)
  let e := C.symm.toAffineMap.comp (B.comp A.toAffineMap)
  have hA := normalMesh_face_bijOn R N hN i s
  have hC := normalMesh_face_bijOn R N hN j t
  have hCback : MapsTo C.symm ((rawMesh R N hN).referenceFace j t)
      ((normalMesh R N hN).referenceFace j t) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hC.surjOn hx
    simpa only [C, AffineEquiv.symm_apply_apply] using hy
  refine ⟨e, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    exact hCback (hB.mapsTo (hA.mapsTo hx))
  · intro x hx y hy hxy
    apply A.injective
    apply hB.injOn (hA.mapsTo hx) (hA.mapsTo hy)
    exact C.symm.injective hxy
  · intro y hy
    obtain ⟨z, hz, hzy⟩ := hB.surjOn (hC.mapsTo hy)
    obtain ⟨x, hx, hxz⟩ := hA.surjOn hz
    refine ⟨x, hx, ?_⟩
    change C.symm (B (A x)) = y
    rw [hxz, hzy, C.symm_apply_apply]
  · intro x hx
    change (R.mesh.T _).forward (C (C.symm (B (A x)))) = (R.mesh.T _).forward (A x)
    rw [C.apply_symm_apply]
    exact hmap (hA.mapsTo hx)

theorem normal_boundaryFitted (R : FixedRealization D) (N : ℕ) (hN : 0 < N) :
    (normalMesh R N hN).BoundaryFitted := by
  intro x hx
  obtain ⟨i, s, hxi, hs⟩ := raw_boundaryFitted R N hN x hx
  exact ⟨i, s, by simpa only [normalMesh_physicalFace] using hxi,
    by simpa only [normalMesh_physicalFace] using hs⟩

def normalFixedRefinement (R : FixedRealization D) (N : ℕ) (hN : 0 < N) :
    FixedRefinement R (normalMesh R N hN) where
  parent := rawParent R N hN
  reference i := (normalizingEquiv R.mesh N hN ((enumeration R.mesh N hN).symm i)).toAffineMap
  referenceInto := by
    intro i x hx
    exact carrier_subset R.mesh N hN _
      ((Host.reparametrizeCell_parent _ _).1.mapsTo hx)
  forwardIdentity := fun _ _ _ => rfl
  faceToFace := normal_faceToFace R N hN
  compatible := normal_compatibleMaps R N hN
  boundaryFitted := normal_boundaryFitted R N hN

theorem normal_uniform_metric (hd : 0 < d) (R : FixedRealization D) :
    ∃ L : ℝ, 0 < L ∧ ∀ (N : ℕ) (hN : 0 < N), (normalMesh R N hN).MetricBounds L := by
  obtain ⟨a, b, κ, ha, hb, hκ, href⟩ := reference_bounds hd R.mesh
  obtain ⟨Lr, hLr, hnorm⟩ := AffineSimplexNormalization.exists_uniform_normalization
    hd (canonicalBasis d) κ hκ
  let Lo := commonChartBound R
  have hLo : 0 < Lo := commonChartBound_pos R
  let L := Lo^2 * Lr
  have hL : 0 < L := by dsimp only [L]; positivity
  refine ⟨L, hL, ?_⟩
  intro N hN
  refine ⟨hL, ?_⟩
  intro i x hx y hy
  let s := (enumeration R.mesh N hN).symm i
  let A := normalizingEquiv R.mesh N hN s
  let Hr := diam (carrier R.mesh N hN s)
  let Hp := diam (cell R.mesh N hN s).cell
  have hs := href N hN s
  have hAffine := hnorm (fineBasis R.mesh N hN s)
    (by simpa only [fineBasis_hull] using hs.2.2.2.1)
    (by simpa only [fineBasis_hull] using hs.2.2.2.2) x y
  have hxA : A x ∈ carrier R.mesh N hN s :=
    (Host.reparametrizeCell_parent (cell R.mesh N hN s) A).1.mapsTo hx
  have hyA : A y ∈ carrier R.mesh N hN s :=
    (Host.reparametrizeCell_parent (cell R.mesh N hN s) A).1.mapsTo hy
  have hOld := (common_biLipschitz R s.1).2 (A x) (carrier_subset R.mesh N hN s hxA)
    (A y) (carrier_subset R.mesh N hN s hyA)
  have hsize := image_diameter_bounds (R.mesh.T s.1) (common_biLipschitz R s.1)
    (carrier_subset R.mesh N hN s) (carrier_compact R.mesh N hN s)
  have hsizeUpper : Hp ≤ Lo * Hr := hsize.2
  have hsizeLower : Hr ≤ Lo * Hp := by
    have h := (div_le_iff₀ hLo).mp hsize.1
    simpa only [mul_comm] using! h
  have hAffLower : (Hr / Lr) * dist x y ≤ dist (A x) (A y) := by
    simpa only [fineBasis_hull] using! hAffine.1
  have hAffUpper : dist (A x) (A y) ≤ Lr * Hr * dist x y := by
    simpa only [fineBasis_hull] using! hAffine.2
  constructor
  · change (Hp / L) * dist x y ≤ dist ((R.mesh.T s.1).forward (A x)) ((R.mesh.T s.1).forward (A y))
    calc
      _ ≤ ((Lo * Hr) / L) * dist x y := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hsizeUpper hL.le) dist_nonneg
      _ = ((Hr / Lr) * dist x y) / Lo := by dsimp only [L]; field_simp [hLo.ne', hLr.ne']
      _ ≤ dist (A x) (A y) / Lo := div_le_div_of_nonneg_right hAffLower hLo.le
      _ ≤ _ := hOld.1
  · change dist ((R.mesh.T s.1).forward (A x)) ((R.mesh.T s.1).forward (A y)) ≤ L * Hp * dist x y
    calc
      _ ≤ Lo * dist (A x) (A y) := hOld.2
      _ ≤ Lo * (Lr * Hr * dist x y) := mul_le_mul_of_nonneg_left hAffUpper hLo.le
      _ = (Lo * Lr * dist x y) * Hr := by ring
      _ ≤ (Lo * Lr * dist x y) * (Lo * Hp) :=
        mul_le_mul_of_nonneg_left hsizeLower (by positivity)
      _ = L * Hp * dist x y := by dsimp only [L]; ring

/-- A fully constructed resolution family, with fixed structural bounds,
complete original-map refinement, and actual min/max sizes. The theorem
deliberately does not claim consecutive-resolution nesting. -/
theorem normal_uniform_refinements (hd : 0 < d) (R : FixedRealization D) :
    ∃ a b κ L : ℝ, 0 < a ∧ 0 < b ∧ 0 < κ ∧ 0 < L ∧
      ∀ (N : ℕ) (hN : 0 < N),
        Nonempty (FixedRefinement R (normalMesh R N hN)) ∧
        (normalMesh R N hN).ShapeBound κ ∧ (normalMesh R N hN).MetricBounds L ∧
        a * (N : ℝ)⁻¹ ≤ (normalMesh R N hN).minDiameter ∧
        (normalMesh R N hN).maxDiameter ≤ b * (N : ℝ)⁻¹ := by
  obtain ⟨a, b, κ, ha, hb, hκ, hbounds⟩ := raw_uniform_bounds hd R
  obtain ⟨L, hL, hmetric⟩ := normal_uniform_metric hd R
  refine ⟨a, b, κ, L, ha, hb, hκ, hL, ?_⟩
  intro N hN
  have he := hbounds N hN
  exact ⟨⟨normalFixedRefinement R N hN⟩, he.2.2, hmetric N hN, he.1, he.2.1⟩

end RitzPk.Completion.Geometry.FixedGrid
