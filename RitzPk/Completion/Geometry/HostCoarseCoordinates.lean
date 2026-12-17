import RitzPk.Completion.Geometry.HostCoarseNodalBounds
import RitzPk.Completion.Geometry.HostSubdivision

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation CompatibleNodal Set MeasureTheory
open scoped Classical NNReal ENNReal Distributions

variable {d : ℕ} {Q : TopologicalSpace.Opens (E d)}

local instance coarseTopFintype (R : BoundaryFittedMesh Q) :
    Fintype (simplicialTopCells R.complex) :=
  (simplicialTopCells_finite R.complex R.finite_faces).fintype

def coordinateLinear (a : Fin d) : E d →ₗ[ℝ] ℝ where
  toFun x := x a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def centralReferenceStar (R : BoundaryFittedMesh Q) (V : Finset (E d)) : Set (E d) :=
  ⋃ t : {t : simplicialTopCells R.complex // ((t.val : Set (E d))∩(V : Set (E d))).Nonempty},
    simplicialTopCellHull R.complex t.val

theorem centralReferenceStar_compact (R : BoundaryFittedMesh Q) (V : Finset (E d)) :
    IsCompact (centralReferenceStar R V) :=
  isCompact_iUnion (fun t => simplicialTopCellHull_isCompact R.complex t.val)

theorem centralReferenceStar_subset_closure (R : BoundaryFittedMesh Q) (V : Finset (E d)) :
    centralReferenceStar R V⊆closure (Q : Set (E d)) := by
  intro x hx
  obtain ⟨t,ht⟩ := mem_iUnion.mp hx
  rw [← R.carrier_eq]
  exact R.complex.convexHull_subset_space t.val.property.1 ht

theorem centralReferenceStar_inside (R : BoundaryFittedMesh Q) (V : Finset (E d))
    (hstar : ∀ t : simplicialTopCells R.complex,
      ((t.val : Set (E d))∩(V : Set (E d))).Nonempty →
        simplicialTopCellHull R.complex t⊆(Q : Set (E d))) :
    centralReferenceStar R V⊆(Q : Set (E d)) := by
  intro x hx
  obtain ⟨t,ht⟩ := mem_iUnion.mp hx
  exact hstar t.val t.property ht

section Host
variable (H : NormalizedHost d) (R : BoundaryFittedMesh H.refDomain)
  (hQ : (H.refDomain : Set (E d))=interior H.chart.refCell)
  (hU : (H.U : Set (E d))=interior H.chart.cell)
  (hF : MapsTo H.chart.forward (interior H.chart.refCell) (interior H.chart.cell))
  (hG : MapsTo H.chart.inverse (interior H.chart.cell) (interior H.chart.refCell))
  (V : Finset (E d))

def centralPhysicalStar : Set (E d) := H.chart.forward '' centralReferenceStar R V

def coarseCoordinateNodes (a : Fin d) (x : E d) : ℝ :=
  if H.chart.inverse x∈V then H.chart.inverse x a else 0

def coarseCoordinate (a : Fin d) : E d → ℝ :=
  interpolant (subdivisionMesh H R hQ hU hF) (coarseCoordinateNodes H V a)

theorem centralPhysicalStar_compact : IsCompact (centralPhysicalStar H R V) := by
  apply (centralReferenceStar_compact R V).image_of_continuousOn
  apply H.chart.forwardCont.mono
  rw [H.refEq]
  exact centralReferenceStar_subset_closure R V

variable
  (hstar : ∀ t : simplicialTopCells R.complex,
    ((t.val : Set (E d))∩(V : Set (E d))).Nonempty →
      simplicialTopCellHull R.complex t⊆(H.refDomain : Set (E d)))

include hQ hU hF hstar in
theorem centralPhysicalStar_inside : centralPhysicalStar H R V⊆(H.U : Set (E d)) := by
  rintro x ⟨y,hy,rfl⟩
  rw [hU]
  exact hF (hQ ▸ centralReferenceStar_inside R V hstar hy)

include hG hstar in
/-- The whole physical star, not just the central cell, controls the
support. Membership in V is read through the original inverse map. -/
theorem coarseCoordinate_active_cell (a : Fin d)
    (i : Fin (subdivisionMesh H R hQ hU hF).n) (b : Fin (d+1))
    (hn : coarseCoordinateNodes H V a (physicalVertex (subdivisionFixedRealization H R hQ hU hF hG).mesh i b)≠0) :
    ((subdivisionFixedRealization H R hQ hU hF hG).mesh.T i).cell⊆centralPhysicalStar H R V := by
  let t := subdivisionEnumeration R i
  let y := (subdivisionFixedRealization H R hQ hU hF hG).mesh.vertices i b
  have hy : y∈H.chart.refCell :=
    subdivisionCarrier_subset H R t (reference_vertex_mem (subdivisionFixedRealization H R hQ hU hF hG).mesh i b)
  have hinv : H.chart.inverse (physicalVertex (subdivisionFixedRealization H R hQ hU hF hG).mesh i b)=y :=
    H.chart.leftInverse hy
  have hyV : y∈V := by
    by_contra h
    apply hn
    simp only [coarseCoordinateNodes,hinv,if_neg h]
  have hyt : y∈(t.val : Set (E d)) := by
    rw [← range_physicalTopCellBasis R.complex t]
    exact mem_range_self b
  rintro x ⟨z,hz,rfl⟩
  refine ⟨z,?_,rfl⟩
  exact mem_iUnion.mpr ⟨⟨t,⟨y,hyt,hyV⟩⟩,hz⟩

include hG hstar in
theorem coarseCoordinate_support (a : Fin d) :
    tsupport (coarseCoordinate H R hQ hU hF V a)⊆centralPhysicalStar H R V :=
  interpolant_tsupport_subset (subdivisionFixedRealization H R hQ hU hF hG) (coarseCoordinateNodes H V a)
    (centralPhysicalStar H R V) (coarseCoordinate_active_cell H R hQ hU hF hG V hstar a)
    (centralPhysicalStar_compact H R V).isClosed

include hG hstar in
theorem coarseCoordinate_compact (a : Fin d) :
    HasCompactSupport (coarseCoordinate H R hQ hU hF V a) :=
  (centralPhysicalStar_compact H R V).of_isClosed_subset isClosed_closure
    (coarseCoordinate_support H R hQ hU hF hG V hstar a)

include hG in
/-- On an entire central reference simplex, nodal affine reproduction
gives the original inverse coordinate at every physical point. -/
theorem coarseCoordinate_eqOn_central_cell (a : Fin d)
    (t : simplicialTopCells R.complex) (htV : t.val⊆V) :
    EqOn (coarseCoordinate H R hQ hU hF V a) (fun x => H.chart.inverse x a)
      (H.chart.forward '' simplicialTopCellHull R.complex t) := by
  let i := (subdivisionEnumeration R).symm t
  have hnodal : coarseCoordinateNodes H V a ∘ physicalVertex (subdivisionFixedRealization H R hQ hU hF hG).mesh i=
      (coordinateLinear a).toAffineMap ∘ referenceBasis (subdivisionFixedRealization H R hQ hU hF hG).mesh i := by
    funext b
    have hy : (subdivisionFixedRealization H R hQ hU hF hG).mesh.vertices i b∈H.chart.refCell :=
      subdivisionCarrier_subset H R (subdivisionEnumeration R i)
        (reference_vertex_mem (subdivisionFixedRealization H R hQ hU hF hG).mesh i b)
    have hyT : (subdivisionFixedRealization H R hQ hU hF hG).mesh.vertices i b∈t.val := by
      change physicalTopCellBasis R.complex (subdivisionEnumeration R
        ((subdivisionEnumeration R).symm t)) b∈t.val
      rw [(subdivisionEnumeration R).apply_symm_apply]
      change physicalTopCellBasis R.complex t b ∈ (t.val : Set (E d))
      rw [← range_physicalTopCellBasis R.complex t]
      exact mem_range_self b
    change (if H.chart.inverse (H.chart.forward ((subdivisionFixedRealization H R hQ hU hF hG).mesh.vertices i b))∈V then
      H.chart.inverse (H.chart.forward ((subdivisionFixedRealization H R hQ hU hF hG).mesh.vertices i b)) a else 0)=(subdivisionFixedRealization H R hQ hU hF hG).mesh.vertices i b a
    rw [H.chart.leftInverse hy,if_pos (htV hyT)]
  have hpiece : referencePiece (subdivisionFixedRealization H R hQ hU hF hG).mesh (coarseCoordinateNodes H V a) i=
      (coordinateLinear a).toAffineMap := by
    change nodal (referenceBasis (subdivisionFixedRealization H R hQ hU hF hG).mesh i)
      (coarseCoordinateNodes H V a ∘ physicalVertex (subdivisionFixedRealization H R hQ hU hF hG).mesh i)=_
    rw [hnodal,nodal_affine_exact]
  intro x hx
  have hxcell : x∈((subdivisionFixedRealization H R hQ hU hF hG).mesh.T i).cell := by
    change x∈H.chart.forward '' simplicialTopCellHull R.complex
      (subdivisionEnumeration R ((subdivisionEnumeration R).symm t))
    rwa [(subdivisionEnumeration R).apply_symm_apply]
  change interpolant (subdivisionFixedRealization H R hQ hU hF hG).mesh (coarseCoordinateNodes H V a) x=_
  rw [interpolant_on_cell (subdivisionFixedRealization H R hQ hU hF hG) _ i hxcell]
  change referencePiece (subdivisionFixedRealization H R hQ hU hF hG).mesh (coarseCoordinateNodes H V a) i (H.chart.inverse x)=_
  rw [hpiece]
  rfl

theorem coarseCoordinateNodes_cap {B : ℝ} (hB : 0≤B)
    (hvertices : ∀ y∈V, ‖y‖≤B) (a : Fin d) (x : E d) :
    ‖coarseCoordinateNodes H V a x‖≤B := by
  unfold coarseCoordinateNodes
  split_ifs with h
  · exact (PiLp.norm_apply_le _ a).trans (hvertices _ h)
  · simpa only [norm_zero] using hB

include hG hstar in
theorem coarseCoordinate_lipschitz {r B : ℝ} (hr : 0<r) (hB : 0≤B)
    (href : ∀ t : simplicialTopCells R.complex,
      r≤physicalInradius (simplicialTopCellHull R.complex t))
    (hvertices : ∀ y∈V, ‖y‖≤B) (L : ℝ≥0) (hHL : H.L≤(L : ℝ)) (a : Fin d) :
    LipschitzWith ⟨(((d+1 : ℕ) : ℝ)/r)*B*(L : ℝ),by positivity⟩
      (coarseCoordinate H R hQ hU hF V a) := by
  apply coarse_interpolant_lipschitz (subdivisionFixedRealization H R hQ hU hF hG) (coarseCoordinateNodes H V a)
    (centralPhysicalStar H R V) (centralPhysicalStar_inside H R hQ hU hF V hstar)
    (coarseCoordinate_active_cell H R hQ hU hF hG V hstar a)
  intro i
  apply coarse_piece_lipschitz (subdivisionFixedRealization H R hQ hU hF hG) (coarseCoordinateNodes H V a) i hr hB
    (href (subdivisionEnumeration R i))
  · have hinv := closedCell_inverse_lipschitz ((subdivisionFixedRealization H R hQ hU hF hG).mesh.T i)
      ((subdivisionFixedRealization H R hQ hU hF hG).chartBiLipschitz i)
    exact hinv.weaken (by exact_mod_cast hHL)
  · intro b
    exact coarseCoordinateNodes_cap H V hB hvertices a _

include hG hstar in
/-- Exact P1 representative in every full Pk space. These are the same
graphs used by highBranchSource_of_coarseRepresentatives. -/
theorem coarseCoordinate_fullPk {r B : ℝ} (hr : 0<r) (hB : 0≤B)
    (href : ∀ t : simplicialTopCells R.complex,
      r≤physicalInradius (simplicialTopCellHull R.complex t))
    (hvertices : ∀ y∈V, ‖y‖≤B) (L : ℝ≥0) (hHL : H.L≤(L : ℝ))
    (k : ℕ) (hk : 1≤k) (a : Fin d) :
    compactSourceH01
      (coarseCoordinate_lipschitz H R hQ hU hF hG V hstar hr hB href hvertices L hHL a)
      (coarseCoordinate_compact H R hQ hU hF hG V hstar a) H.U
      ((coarseCoordinate_support H R hQ hU hF hG V hstar a).trans
        (centralPhysicalStar_inside H R hQ hU hF V hstar))∈
      ((subdivisionMesh H R hQ hU hF).pkStage k).V :=
  coarse_compactSourceH01_mem (subdivisionFixedRealization H R hQ hU hF hG) (coarseCoordinateNodes H V a) k hk _ _ _

/-- The physical support volume is bounded independently of the image
center. This uses an actual containing ball and translation invariance
of volume, without convexity of the nonlinear physical host. -/
theorem centralPhysicalStar_volume (L : ℝ≥0) (hHL : H.L≤(L : ℝ))
    (p : E d) (hp : p∈H.chart.refCell) {Dref : ℝ}
    (hdiam : Metric.diam H.chart.refCell≤Dref) :
    (volume (centralPhysicalStar H R V)).toReal≤
      (volume (Metric.closedBall (0 : E d) ((L : ℝ)*Dref))).toReal := by
  have hball : centralPhysicalStar H R V⊆
      Metric.closedBall (H.chart.forward p) ((L : ℝ)*Dref) := by
    rintro x ⟨y,hy,rfl⟩
    have hyr : y∈H.chart.refCell := by
      rw [H.refEq]
      exact centralReferenceStar_subset_closure R V hy
    exact ((H.biLip y hyr p hp).2).trans
      (mul_le_mul hHL
        ((Metric.dist_le_diam_of_mem (chart_ref_compact H.chart).isBounded hyr hp).trans hdiam)
        (dist_nonneg) L.coe_nonneg)
  have he : volume (Metric.closedBall (H.chart.forward p) ((L : ℝ)*Dref))=
      volume (Metric.closedBall (0 : E d) ((L : ℝ)*Dref)) := by
    have hpre : (fun x : E d => x+H.chart.forward p) ⁻¹'
        Metric.closedBall (H.chart.forward p) ((L : ℝ)*Dref)=
        Metric.closedBall (0 : E d) ((L : ℝ)*Dref) := by
      ext x
      change dist (x+H.chart.forward p) (H.chart.forward p)≤(L : ℝ)*Dref ↔
        dist x 0≤(L : ℝ)*Dref
      have hd : dist (x+H.chart.forward p) (H.chart.forward p)=dist x 0 := by
        simpa only [zero_add] using dist_add_right x (0 : E d) (H.chart.forward p)
      rw [hd]
    have hm := (measurePreserving_add_right (volume : Measure (E d))
      (H.chart.forward p)).measure_preimage (s := Metric.closedBall (H.chart.forward p) ((L:ℝ)*Dref)) (Metric.isClosed_closedBall.measurableSet.nullMeasurableSet (μ := volume))
    rw [hpre] at hm
    exact hm.symm
  have h := (measure_mono hball).trans_eq he
  exact ENNReal.toReal_mono (isCompact_closedBall (0 : E d) ((L : ℝ)*Dref)).measure_lt_top.ne h

end Host

/-- One class constant is selected before the host, its translated
image, its actual coarse subdivision and the free probe. The reference
inradius and vertex/diameter caps are genuine fixed coarse data. -/
theorem exists_uniform_coarse_coordinate_reaction (d k : ℕ) (hk : 1≤k)
    (r B Dref : ℝ) (hr : 0<r) (hB : 0≤B) (L : ℝ≥0) :
    ∃ C : ℝ, 0<C ∧ ∀ (H : NormalizedHost d) (R : BoundaryFittedMesh H.refDomain)
      (hQ : (H.refDomain : Set (E d))=interior H.chart.refCell)
      (hU : (H.U : Set (E d))=interior H.chart.cell)
      (hF : MapsTo H.chart.forward (interior H.chart.refCell) (interior H.chart.cell))
      (hG : MapsTo H.chart.inverse (interior H.chart.cell) (interior H.chart.refCell))
      (V : Finset (E d))
      (hstar : ∀ t : simplicialTopCells R.complex,
        ((t.val : Set (E d))∩(V : Set (E d))).Nonempty →
          simplicialTopCellHull R.complex t⊆(H.refDomain : Set (E d)))
      (href : ∀ t : simplicialTopCells R.complex,
        r≤physicalInradius (simplicialTopCellHull R.complex t))
      (hvertices : ∀ y∈V, ‖y‖≤B) (hHL : H.L≤(L : ℝ))
      (p : E d) (hp : p∈H.chart.refCell)
      (hdiam : Metric.diam H.chart.refCell≤Dref) (a : Fin d),
      let hf := coarseCoordinate_lipschitz H R hQ hU hF hG V hstar hr hB href hvertices L hHL a
      let hs := coarseCoordinate_compact H R hQ hU hF hG V hstar a
      let hin := (coarseCoordinate_support H R hQ hU hF hG V hstar a).trans
        (centralPhysicalStar_inside H R hQ hU hF V hstar)
      let z := compactSourceH01 hf hs H.U hin
      z∈((subdivisionMesh H R hQ hU hF).pkStage k).V ∧
      ‖H01_gradient H.U z‖≤((((d+1 : ℕ) : ℝ)/r)*B*(L : ℝ))*
        Real.sqrt (volume (Metric.closedBall (0 : E d) ((L : ℝ)*Dref))).toReal ∧
      ∀ v : FreeMappedProbe (subdivisionMesh H R hQ hU hF) (fun _=>k),
        freeMappedSup v≠⊤ → |freeMappedPair v z|≤C*(freeMappedSup v).toReal := by
  obtain ⟨C₀,hC₀,hreaction⟩ := exists_coarse_nodal_reaction_constant d k hk r hr L
  let A : ℝ := (((d+1 : ℕ) : ℝ)/r)*B*(L : ℝ)
  let W : ℝ := (volume (Metric.closedBall (0 : E d) ((L : ℝ)*Dref))).toReal
  have hA : 0≤A := by dsimp only [A]; positivity
  have hW : 0≤W := ENNReal.toReal_nonneg
  let C : ℝ := C₀*A*W+1
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro H R hQ hU hF hG V hstar href hvertices hHL p hp hdiam a
  dsimp only
  let f := coarseCoordinate H R hQ hU hF V a
  let hf := coarseCoordinate_lipschitz H R hQ hU hF hG V hstar hr hB href hvertices L hHL a
  let hs := coarseCoordinate_compact H R hQ hU hF hG V hstar a
  let hin := (coarseCoordinate_support H R hQ hU hF hG V hstar a).trans
    (centralPhysicalStar_inside H R hQ hU hF V hstar)
  let K := centralPhysicalStar H R V
  have hK := centralPhysicalStar_compact H R V
  have hsK := coarseCoordinate_support H R hQ hU hF hG V hstar a
  have hvol : (volume K).toReal≤W := centralPhysicalStar_volume H R V L hHL p hp hdiam
  refine ⟨coarseCoordinate_fullPk H R hQ hU hF hG V hstar hr hB href hvertices L hHL k hk a,?_,?_⟩
  · exact (compactSourceH01_gradient_L2_bound hf hs hin K hK hsK).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvol) hA)
  · intro v hv
    have hinv (i : Fin (subdivisionFixedRealization H R hQ hU hF hG).mesh.n) :
        LipschitzOnWith L ((subdivisionFixedRealization H R hQ hU hF hG).mesh.T i).inverse ((subdivisionFixedRealization H R hQ hU hF hG).mesh.T i).cell :=
      (closedCell_inverse_lipschitz ((subdivisionFixedRealization H R hQ hU hF hG).mesh.T i) ((subdivisionFixedRealization H R hQ hU hF hG).chartBiLipschitz i)).weaken
        (by exact_mod_cast hHL)
    have h := hreaction H.U (subdivisionFixedRealization H R hQ hU hF hG) (fun i => href (subdivisionEnumeration R i)) hinv
      f ⟨A,hA⟩ hf hs hin K hK hsK v hv
    have hb : C₀*A*(volume K).toReal≤C := by
      have h₁ := mul_le_mul_of_nonneg_left hvol (mul_nonneg hC₀.le hA)
      dsimp only [C]
      linarith
    exact h.trans (mul_le_mul_of_nonneg_right hb ENNReal.toReal_nonneg)

end RitzPk.Completion.Geometry.Host
