import RitzPk.Completion.Geometry.SuppliedFamilyInteriorHosts
import RitzPk.Completion.Geometry.HostTransport
import RitzPk.Completion.Core.Seed
import RitzPk.Polynomial.SimilarityEnergy
import RitzMain.Geometry.PhysicalSimilarityInradius

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.SuppliedFamily
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open FixedGrid
open scoped Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def referenceChange (q : AffineBasis (Fin (d+1)) ℝ (E d)) : E d≃ᵃ[ℝ]E d :=
  AffineSimplexNormalization.basisEquiv q (canonicalBasis d)

theorem referenceChange_hull (q : AffineBasis (Fin (d+1)) ℝ (E d)) :
    referenceChange q '' affineBasisHull q=affineBasisHull (canonicalBasis d) :=
  AffineSimplexNormalization.basisEquiv_image q (canonicalBasis d)

/-- A fixed reference affine equivalence has one genuine global
two-sided distance bound, selected before any physical chart. -/
theorem referenceChange_bounds (hd : 0<d)
    (q : AffineBasis (Fin (d+1)) ℝ (E d)) :
    ∃ C : ℝ, 0<C ∧ ∀ x y : E d,
      dist x y/C≤dist (referenceChange q x) (referenceChange q y) ∧
      dist (referenceChange q x) (referenceChange q y)≤C*dist x y := by
  letI : NeZero d := ⟨hd.ne'⟩
  let b := canonicalBasis d
  let D : ℝ := diam (affineBasisHull b)
  let r : ℝ := physicalInradius (affineBasisHull b)
  have hr : 0<r := physicalInradius_pos_of_nonempty_interior
    (affineBasisHull_isCompact b).isBounded (affineBasisHull_interior_nonempty b)
  let κ : ℝ := D/r+1
  have hκ : 0<κ := add_pos_of_nonneg_of_pos
    (div_nonneg diam_nonneg hr.le) zero_lt_one
  have hshape : D/r≤κ := le_add_of_nonneg_right zero_le_one
  have hD : 0<D := (AffineSimplexNormalization.physical_ball_of_shape hd b hκ hr hshape).1
  obtain ⟨a,ha,hbound⟩ := AffineSimplexNormalization.exists_uniform_normalization hd q κ hκ
  let C : ℝ := a*D+a/D
  have hC : 0<C := add_pos (mul_pos ha hD) (div_pos ha hD)
  refine ⟨C,hC,?_⟩
  intro x y
  have h := hbound b hr hshape x y
  constructor
  · calc
      dist x y/C≤dist x y/(a/D) :=
        div_le_div_of_nonneg_left dist_nonneg (div_pos ha hD)
          (le_add_of_nonneg_left (mul_pos ha hD).le)
      _=(D/a)*dist x y := by field_simp [ha.ne',hD.ne'] <;> ring
      _≤dist (referenceChange q x) (referenceChange q y) := h.1
  · exact h.2.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (div_pos ha hD).le) dist_nonneg)

/-- Only the physical coordinates change here. Both closed-cell inverse
laws and global measurability are proved for the literal composed maps. -/
def physicalHomeomorphCell (T : MappedCell d) (e : E d≃ₜE d) : MappedCell d where
  cell := e '' T.cell
  compactCell := T.compactCell.image e.continuous
  refCell := T.refCell
  boundedRef := T.boundedRef
  forward := e ∘ T.forward
  inverse := T.inverse ∘ e.symm
  mapsForward := fun x hx => ⟨T.forward x,T.mapsForward hx,rfl⟩
  mapsInverse := by
    rintro _ ⟨x,hx,rfl⟩
    simpa only [Function.comp_apply,e.symm_apply_apply] using T.mapsInverse hx
  leftInverse := by
    intro x hx
    simp only [Function.comp_apply,e.symm_apply_apply,T.leftInverse hx]
  rightInverse := by
    rintro _ ⟨x,hx,rfl⟩
    simp only [Function.comp_apply,e.symm_apply_apply,T.rightInverse hx]
  forwardCont := e.continuous.continuousOn.comp T.forwardCont (mapsTo_univ _ _)
  inverseCont := T.inverseCont.comp e.symm.continuous.continuousOn (by
    rintro _ ⟨x,hx,rfl⟩
    simpa only [e.symm_apply_apply] using hx)
  inverseMeasurable := T.inverseMeasurable.comp e.symm.continuous.measurable

def normalizedCell (T : MappedCell d)
    (q : AffineBasis (Fin (d+1)) ℝ (E d)) (center : E d)
    (h : ℝ) (hh : 0<h) : MappedCell d :=
  physicalHomeomorphCell (Host.reparametrizeCell T (referenceChange q))
    (similarityHomeomorph (LinearIsometryEquiv.refl ℝ (E d)) center hh.ne').symm

theorem normalizedCell_reference (T : MappedCell d)
    (q : AffineBasis (Fin (d+1)) ℝ (E d)) (center : E d)
    (h : ℝ) (hh : 0<h)
    (href : T.refCell=affineBasisHull (canonicalBasis d)) :
    (normalizedCell T q center h hh).refCell=affineBasisHull q := by
  change (referenceChange q).symm '' T.refCell=affineBasisHull q
  rw [href,← referenceChange_hull q,image_image]
  simp only [AffineEquiv.symm_apply_apply,image_id']

theorem normalizedCell_forward (T : MappedCell d)
    (q : AffineBasis (Fin (d+1)) ℝ (E d)) (center : E d)
    (h : ℝ) (hh : 0<h) (x : E d) :
    (normalizedCell T q center h hh).forward x=
      similarityInv (LinearIsometryEquiv.refl ℝ (E d)) center h
        (T.forward (referenceChange q x)) := rfl

theorem normalizedCell_inverse (T : MappedCell d)
    (q : AffineBasis (Fin (d+1)) ℝ (E d)) (center : E d)
    (h : ℝ) (hh : 0<h) (x : E d) :
    (normalizedCell T q center h hh).inverse x=
      (referenceChange q).symm
        (T.inverse (similarityMap (LinearIsometryEquiv.refl ℝ (E d)) center h x)) := rfl

/-- Exact recovery of the old physical chart on every reference point.
This is an isotropic physical similarity, not an arbitrary affine change
of a Euclidean Ritz pairing. -/
theorem normalizedCell_recover_forward (T : MappedCell d)
    (q : AffineBasis (Fin (d+1)) ℝ (E d)) (center : E d)
    (h : ℝ) (hh : 0<h) (x : E d) :
    similarityMap (LinearIsometryEquiv.refl ℝ (E d)) center h
        ((normalizedCell T q center h hh).forward x)=T.forward (referenceChange q x) :=
  similarityMap_inv (LinearIsometryEquiv.refl ℝ (E d)) center hh.ne' _

theorem normalizedCell_recover_cell (T : MappedCell d)
    (q : AffineBasis (Fin (d+1)) ℝ (E d)) (center : E d)
    (h : ℝ) (hh : 0<h) :
    similarityMap (LinearIsometryEquiv.refl ℝ (E d)) center h ''
      (normalizedCell T q center h hh).cell=T.cell := by
  change similarityMap (LinearIsometryEquiv.refl ℝ (E d)) center h ''
    (similarityInv (LinearIsometryEquiv.refl ℝ (E d)) center h '' T.cell)=T.cell
  rw [image_image]
  simp only [similarityMap_inv _ _ hh.ne',image_id']

theorem normalizedCell_recover_interior (T : MappedCell d)
    (q : AffineBasis (Fin (d+1)) ℝ (E d)) (center : E d)
    (h : ℝ) (hh : 0<h) :
    similarityMap (LinearIsometryEquiv.refl ℝ (E d)) center h ''
      interior (normalizedCell T q center h hh).cell=interior T.cell := by
  erw [(similarityHomeomorph (LinearIsometryEquiv.refl ℝ (E d)) center hh.ne').image_interior,
    normalizedCell_recover_cell T q center h hh]

theorem normalizedCell_interior_image (T : MappedCell d)
    (q : AffineBasis (Fin (d+1)) ℝ (E d)) (center : E d)
    (h : ℝ) (hh : 0<h)
    (hinside : T.forward '' interior T.refCell=interior T.cell) :
    (normalizedCell T q center h hh).forward ''
        interior (normalizedCell T q center h hh).refCell=
      interior (normalizedCell T q center h hh).cell := by
  let e := (similarityHomeomorph (LinearIsometryEquiv.refl ℝ (E d)) center hh.ne').symm
  have hA := reparametrize_interior_image T (referenceChange q) hinside
  calc
    _=e '' ((Host.reparametrizeCell T (referenceChange q)).forward ''
        interior (Host.reparametrizeCell T (referenceChange q)).refCell) := by
      rw [image_image] <;> rfl
    _=e '' interior T.cell := by rw [hA] <;> rfl
    _=interior (normalizedCell T q center h hh).cell := e.image_interior T.cell

theorem normalizedCell_regular (T : MappedCell d)
    (q : AffineBasis (Fin (d+1)) ℝ (E d)) (center : E d)
    (h : ℝ) (hh : 0<h) (hregular : closure (interior T.cell)=T.cell) :
    closure (interior (normalizedCell T q center h hh).cell)=
      (normalizedCell T q center h hh).cell := by
  let e := (similarityHomeomorph (LinearIsometryEquiv.refl ℝ (E d)) center hh.ne').symm
  change closure (interior (e '' T.cell))=e '' T.cell
  rw [← e.image_interior,← e.image_closure,hregular]

theorem normalizedCell_distance (T : MappedCell d)
    (q : AffineBasis (Fin (d+1)) ℝ (E d)) (center : E d)
    (h : ℝ) (hh : 0<h) (x y : E d) :
    dist ((normalizedCell T q center h hh).forward x)
        ((normalizedCell T q center h hh).forward y)=
      h⁻¹*dist (T.forward (referenceChange q x)) (T.forward (referenceChange q y)) := by
  change dist (h⁻¹ • (T.forward (referenceChange q x)-center))
      (h⁻¹ • (T.forward (referenceChange q y)-center))=_
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hh),
    dist_eq_norm]
  congr 1
  congr 1
  abel

/-- The actual physical size cancels, leaving only the original normalized
chart constant and the one fixed reference-change constant. -/
theorem normalizedCell_biLipschitz (T : MappedCell d)
    (q : AffineBasis (Fin (d+1)) ℝ (E d)) (center : E d)
    (h L C : ℝ) (hh : 0<h) (hL : 0<L) (hC : 0<C)
    (hmetric : ∀ x∈T.refCell, ∀ y∈T.refCell,
      (h/L)*dist x y≤dist (T.forward x) (T.forward y) ∧
      dist (T.forward x) (T.forward y)≤L*h*dist x y)
    (hchange : ∀ x y : E d,
      dist x y/C≤dist (referenceChange q x) (referenceChange q y) ∧
      dist (referenceChange q x) (referenceChange q y)≤C*dist x y) :
    ClosedCellBiLipschitz (normalizedCell T q center h hh) (L*C) := by
  refine ⟨mul_pos hL hC,?_⟩
  intro x hx y hy
  have hxA := (Host.reparametrizeCell_parent T (referenceChange q)).1.mapsTo hx
  have hyA := (Host.reparametrizeCell_parent T (referenceChange q)).1.mapsTo hy
  have hold := hmetric _ hxA _ hyA
  simp only [normalizedCell_distance]
  constructor
  · calc
      dist x y/(L*C)=h⁻¹*((h/L)*(dist x y/C)) := by
        field_simp [hL.ne',hC.ne',hh.ne'] <;> ring
      _≤h⁻¹*((h/L)*dist (referenceChange q x) (referenceChange q y)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hchange x y).1 (div_pos hh hL).le)
          (inv_pos.mpr hh).le
      _≤h⁻¹*dist (T.forward (referenceChange q x)) (T.forward (referenceChange q y)) :=
        mul_le_mul_of_nonneg_left hold.1 (inv_pos.mpr hh).le
  · calc
      _≤h⁻¹*(L*h*dist (referenceChange q x) (referenceChange q y)) :=
        mul_le_mul_of_nonneg_left hold.2 (inv_pos.mpr hh).le
      _≤h⁻¹*(L*h*(C*dist x y)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hchange x y).2 (mul_pos hL hh).le)
        (inv_pos.mpr hh).le
      _=(L*C)*dist x y := by field_simp [hh.ne'] <;> ring

theorem referenceDomain_closure (q : AffineBasis (Fin (d+1)) ℝ (E d))
    (Q : TopologicalSpace.Opens (E d))
    (hQ : (Q:Set (E d))=interior (affineBasisHull q)) :
    closure (Q:Set (E d))=affineBasisHull q := by
  rw [hQ]
  exact Set.Subset.antisymm
    (closure_minimal interior_subset (affineBasisHull_isCompact q).isClosed)
    (affineBasisHull_subset_closure_interior q)

/-- A literal original NormalizedHost, not an additional host interface.
The fixed boundary mesh B is retained without a mesh equivalence or cast. -/
def preparedNormalizedHost (hd : 0<d)
    (q : AffineBasis (Fin (d+1)) ℝ (E d))
    (Q : TopologicalSpace.Opens (E d)) (B : BoundaryFittedMesh Q)
    (hQ : (Q:Set (E d))=interior (affineBasisHull q))
    (L C : ℝ) (hL : 0<L) (hC : 0<C)
    (hchange : ∀ x y : E d,
      dist x y/C≤dist (referenceChange q x) (referenceChange q y) ∧
      dist (referenceChange q x) (referenceChange q y)≤C*dist x y)
    (M : MappedMesh Ω) (host : Fin M.n) (hmetric : M.MetricBounds L)
    (href : (M.T host).refCell=affineBasisHull (canonicalBasis d))
    (hinside : (M.T host).forward '' interior (M.T host).refCell=interior (M.T host).cell)
    (center : E d) : NormalizedHost d where
  U := ⟨interior (normalizedCell (M.T host) q center (diam (M.T host).cell)
    (FixedChart.cell_diameter_pos hd M host)).cell,isOpen_interior⟩
  refDomain := Q
  referenceMesh := B
  chart := normalizedCell (M.T host) q center (diam (M.T host).cell)
    (FixedChart.cell_diameter_pos hd M host)
  refVertices := q
  refIndependent := q.ind
  refSimplex := normalizedCell_reference _ _ _ _ _ href
  refEq := (normalizedCell_reference _ _ _ _ _ href).trans (referenceDomain_closure q Q hQ).symm
  physEq := (normalizedCell_regular _ _ _ _ _
    (cell_regular_of_interior_image M host hinside)).symm
  L := max 1 (L*C)
  Lpos := zero_lt_one.trans_le (le_max_left _ _)
  biLip := by
    have hb := normalizedCell_biLipschitz (M.T host) q center (diam (M.T host).cell)
      L C (FixedChart.cell_diameter_pos hd M host) hL hC (hmetric.2 host) hchange
    intro x hx y hy
    exact ⟨(div_le_div_of_nonneg_left dist_nonneg (mul_pos hL hC)
      (le_max_right 1 (L*C))).trans (hb.2 x hx y hy).1,
      (hb.2 x hx y hy).2.trans (mul_le_mul_of_nonneg_right (le_max_right 1 (L*C)) dist_nonneg)⟩

def preparedSignedHost (hd : 0<d)
    (q : AffineBasis (Fin (d+1)) ℝ (E d))
    (Q : TopologicalSpace.Opens (E d)) (B : BoundaryFittedMesh Q)
    (hQ : (Q:Set (E d))=interior (affineBasisHull q))
    (L C : ℝ) (hL : 0<L) (hC : 0<C)
    (hchange : ∀ x y : E d,
      dist x y/C≤dist (referenceChange q x) (referenceChange q y) ∧
      dist (referenceChange q x) (referenceChange q y)≤C*dist x y)
    (M : MappedMesh Ω) (host : Fin M.n) (hmetric : M.MetricBounds L)
    (href : (M.T host).refCell=affineBasisHull (canonicalBasis d))
    (hinside : (M.T host).forward '' interior (M.T host).refCell=interior (M.T host).cell)
    (center : E d) : SignedHostClass Q B (max 1 (L*C)) := by
  let H := preparedNormalizedHost hd q Q B hQ L C hL hC hchange M host hmetric href hinside center
  have hrefH : H.chart.refCell=affineBasisHull q := normalizedCell_reference (M.T host) q center _ (FixedChart.cell_diameter_pos hd M host) href
  have hinsideH : H.chart.forward '' interior H.chart.refCell=interior H.chart.cell :=
    normalizedCell_interior_image (M.T host) q center _ (FixedChart.cell_diameter_pos hd M host) hinside
  refine {
    host := H
    sameReference := rfl
    sameBoundaryMesh := HEq.rfl
    referenceInterior := ?_
    physicalInterior := rfl
    mapsInterior := ?_
    mapsInverseInterior := ?_
    metricBound := le_rfl }
  · rw [hrefH]
    exact hQ
  · intro x hx
    change H.chart.forward x∈interior H.chart.cell
    rw [← hinsideH]
    refine ⟨x,?_,rfl⟩
    rwa [hrefH,← hQ]
  · intro y hy
    change y∈interior H.chart.cell at hy
    rw [← hinsideH] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    change H.chart.inverse (H.chart.forward x)∈(Q:Set (E d))
    rw [H.chart.leftInverse (interior_subset hx)]
    rwa [hrefH,← hQ] at hx

/-- The normalized chart and boundary template are actual constructions
on localized cells of the same prepared family. Lhost is fixed before
the domain, realization, physical region, level or cell. -/
theorem uniform_localized_signed_hosts (hd : 0<d)
    (q : AffineBasis (Fin (d+1)) ℝ (E d))
    (Q : TopologicalSpace.Opens (E d)) (B : BoundaryFittedMesh Q)
    (hQ : (Q:Set (E d))=interior (affineBasisHull q))
    (L κ : ℝ) (hL : 0<L) (hκ : 0<κ) :
    ∃ Lhost : ℝ, 1≤Lhost ∧
      ∀ (D : TopologicalSpace.Opens (E d)) (R : FixedRealization D),
        R.mesh.MetricBounds L → R.mesh.ShapeBound κ →
        ∀ W : Set (E d), IsOpen W → W.Nonempty → W⊆(D:Set (E d)) →
          ∃ j₀ : ℕ, ∀ j≥j₀, ∃ host : Fin (dyadicMesh R j).n,
            ∃ center : E d, ∃ H : SignedHostClass Q B Lhost,
              center∈((dyadicMesh R j).T host).cell ∧
              ((dyadicMesh R j).T host).cell⊆W ∧
              H.host.chart=normalizedCell ((dyadicMesh R j).T host) q center
                (diam ((dyadicMesh R j).T host).cell)
                (FixedChart.cell_diameter_pos hd (dyadicMesh R j) host) ∧
              similarityMap (LinearIsometryEquiv.refl ℝ (E d)) center
                  (diam ((dyadicMesh R j).T host).cell) '' (H.host.U:Set (E d))=
                interior ((dyadicMesh R j).T host).cell := by
  obtain ⟨C,hC,hchange⟩ := referenceChange_bounds hd q
  obtain ⟨Lp,hLp,hprepared⟩ := exists_uniform_normal_metric hd L κ hL hκ
  refine ⟨max 1 (Lp*C),le_max_left _ _,?_⟩
  intro D R hmetric hshape W hW hne hsub
  obtain ⟨j₀,hj₀⟩ := dyadic_interior_host_exists hd R W hW hne hsub
  refine ⟨j₀,?_⟩
  intro j hj
  obtain ⟨host,hWcell,href,hinside⟩ := hj₀ j hj
  have hmetric' : (dyadicMesh R j).MetricBounds Lp :=
    hprepared D R hmetric hshape (2^j) (pow_pos (by norm_num : (0:ℕ)<2) j)
  let center := ((dyadicMesh R j).T host).forward (canonicalBasis d 0)
  have hcenter : center∈((dyadicMesh R j).T host).cell := by
    apply ((dyadicMesh R j).T host).mapsForward
    rw [href]
    exact subset_convexHull ℝ _ (mem_range_self 0)
  let H := preparedSignedHost hd q Q B hQ Lp C hLp hC hchange (dyadicMesh R j)
    host hmetric' href hinside center
  exact ⟨host,center,H,hcenter,hWcell,rfl,normalizedCell_recover_interior ((dyadicMesh R j).T host) q center _ (FixedChart.cell_diameter_pos hd (dyadicMesh R j) host)⟩

/-- The reference basis is the actual enclosing simplex of the seed.
It is fixed before any catalogue member and is unrelated to trial-space
restriction to degree one. -/
def canonicalReferenceBasis {k : ℕ} (S : EnclosedSeed d k) :
    AffineBasis (Fin (d+1)) ℝ (E d) :=
  ⟨S.outerVertices,S.outerIndependent,
    S.outerIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [E])⟩

theorem canonicalReference_domain {k : ℕ} (S : EnclosedSeed d k) :
    (S.geometry.outer:Set (E d))=interior (affineBasisHull (canonicalReferenceBasis S)) := by
  change (S.geometry.outer:Set (E d))=interior (convexHull ℝ (range S.outerVertices))
  rw [← S.outerHull]
  exact S.outerActual

theorem uniform_canonical_localized_signed_hosts {k : ℕ} (hd : 0<d)
    (S : EnclosedSeed d k) (L κ : ℝ) (hL : 0<L) (hκ : 0<κ) :
    ∃ Lhost : ℝ, 1≤Lhost ∧
      ∀ (D : TopologicalSpace.Opens (E d)) (R : FixedRealization D),
        R.mesh.MetricBounds L → R.mesh.ShapeBound κ →
        ∀ W : Set (E d), IsOpen W → W.Nonempty → W⊆(D:Set (E d)) →
          ∃ j₀ : ℕ, ∀ j≥j₀, ∃ host : Fin (dyadicMesh R j).n,
            ∃ center : E d,
            ∃ H : SignedHostClass S.geometry.outer (S.geometry.completedMesh 0) Lhost,
              center∈((dyadicMesh R j).T host).cell ∧
              ((dyadicMesh R j).T host).cell⊆W ∧
              H.host.chart=normalizedCell ((dyadicMesh R j).T host)
                (canonicalReferenceBasis S) center (diam ((dyadicMesh R j).T host).cell)
                (FixedChart.cell_diameter_pos hd (dyadicMesh R j) host) ∧
              similarityMap (LinearIsometryEquiv.refl ℝ (E d)) center
                  (diam ((dyadicMesh R j).T host).cell) '' (H.host.U:Set (E d))=
                interior ((dyadicMesh R j).T host).cell :=
  uniform_localized_signed_hosts hd (canonicalReferenceBasis S)
    S.geometry.outer (S.geometry.completedMesh 0) (canonicalReference_domain S) L κ hL hκ

end RitzPk.Completion.Geometry.SuppliedFamily
