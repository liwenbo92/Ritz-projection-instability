import RitzPk.Completion.Public.AvailableHostGeometry
import RitzPk.Completion.Core.AffineInsertionPlacedCertificate

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.AvailableHost
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter
open scoped Classical NNReal BigOperators ENNReal Distributions

variable {d k : ℕ} {U Ω : TopologicalSpace.Opens (E d)}

/-- A whole affine original chart gives an actual physical polynomial
of the same total degree. Its arbitrary off-reference extension is never
identified with the affine map. -/
theorem mappedAffineCell_polynomial (M : MappedMesh Ω)
    (u : (M.pkStage k).V) (i : Fin M.n) (ha : M.WholeMapAffine i) :
    ∃ p : totalDegreeSpace d k,
      H01_value Ω u.val =ᵐ[volume.restrict (M.T i).cell] p.val := by
  obtain ⟨c,hc⟩ := (mem_fullMappedP_iff Ω (fun _ => k) M.T u.val).mp
    u.property i
  let p : totalDegreeSpace d k :=
    ⟨evalPolynomial c ∘ (chartEquiv M i ha).symm,
      totalDegree_comp_affine ⟨c,rfl⟩ (chartEquiv M i ha).symm.toAffineMap⟩
  refine ⟨p,?_⟩
  filter_upwards [hc,ae_restrict_mem (M.T i).compactCell.measurableSet] with x hx hcell
  exact hx.trans (congrArg (evalPolynomial c) (chartEquiv_inverse M i ha hcell))

/-- Local polynomial bounds and the genuine ambient weak gradient
produce whole-cell matching on the actual convex patch. This is a local
Lipschitz argument; it does not impose a zero trace on the probe. -/
theorem affinePatch_matched_from_representatives (N : BoundaryFittedMesh U)
    (hconv : Convex ℝ (U : Set (E d))) (u : H01 Ω)
    (p : simplicialTopCells N.complex → totalDegreeSpace d k)
    (hp : ∀ s, H01_value Ω u =ᵐ[volume.restrict (simplicialTopCellHull N.complex s)]
      (p s).val) :
    ∃ q : matchedLocalPk (fun _ : simplicialTopCells N.complex => k)
        (simplicialTopCellHull N.complex),
      (∀ s, q.val s=p s) ∧
      ∀ s, H01_value Ω u =ᵐ[volume.restrict (simplicialTopCellHull N.complex s)]
        (q.val s).val := by
  letI : Fintype (simplicialTopCells N.complex) :=
    (simplicialTopCells_finite N.complex N.finite_faces).fintype
  have hgrad (s : simplicialTopCells N.complex) :
      ∀ᵐ x : E d ∂volume, x ∈ simplicialTopCellHull N.complex s →
        u.val.2 x=gradient (p s).val x := by
    obtain ⟨c,hc⟩ := (mem_totalDegreeSpace_iff (p s).val).mp (p s).property
    have h := H01_gradient_eq_polynomialGradient_on_convex Ω u
      (simplicialTopCellHull N.complex s) (convex_convexHull ℝ _) c
      (by rw [hc]; exact hp s)
    rw [hc] at h
    exact (ae_restrict_iff' (simplicialTopCellHull_measurableSet N.complex s)).mp h
  choose L hL using fun s => polynomialGradient_bound_on_compact
    (p s).property (simplicialTopCellHull_isCompact N.complex s)
  let C : ℝ≥0 := ∑ s, L s
  have hLC (s : simplicialTopCells N.complex) : L s ≤ C :=
    Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ s)
  have hbound : ∀ᵐ x : E d ∂volume.restrict (U : Set (E d)), ‖u.val.2 x‖ ≤ (C : ℝ) := by
    apply (ae_restrict_iff' U.isOpen.measurableSet).mpr
    filter_upwards [Filter.eventually_all.2 hgrad,
      simplicialTopCellHull_ae_cover U N.complex N.finite_faces N.carrier_eq]
      with x hx hcover hxU
    obtain ⟨s,hs⟩ := hcover hxU
    rw [hx s hs]
    exact (hL s x hs).trans (NNReal.coe_le_coe.mpr (hLC s))
  obtain ⟨g,hLip,hg⟩ := WeakPairMollification.exists_lipschitzRepresentative_on_convexOpen
    u.val (H01_hasWeakGradientL2 Ω u.property) (U : Set (E d)) U.isOpen hconv hbound
  have hrep (s : simplicialTopCells N.complex) :
      (H01_value Ω u : E d → ℝ) =ᵐ[volume.restrict (simplicialTopCellHull N.complex s)] g := by
    apply (convex_ae_restrict_iff_interior _ (convex_convexHull ℝ _) _ _).mpr
    apply (ae_restrict_iff' isOpen_interior.measurableSet).mpr
    filter_upwards [(ae_restrict_iff' U.isOpen.measurableSet).mp hg] with x hx hxs
    exact hx (N.interior_fit s hxs)
  have hwhole (s : simplicialTopCells N.complex) :
      EqOn g (p s).val (simplicialTopCellHull N.complex s) :=
    Measure.eqOn_of_ae_eq ((hrep s).symm.trans (hp s)) hLip.continuous.continuousOn
      (totalDegree_contDiff (p s).property).continuous.continuousOn
      (affineTopCell_subset_closure_interior N.complex s)
  have hmatch : p ∈ matchedLocalPk (fun _ => k) (simplicialTopCellHull N.complex) := by
    intro s t x hs ht
    exact (hwhole s hs).symm.trans (hwhole t ht)
  exact ⟨⟨p,hmatch⟩,fun _ => rfl,hp⟩

/-- The ambient full mapped space restricts to the complete free tuple
on the actual retained affine patch. Whole-cell values are bounded by
the actual ambient essential supremum. No exterior affinity is needed. -/
theorem mapped_restrict_affinePatch (N : BoundaryFittedMesh U)
    (hconv : Convex ℝ (U : Set (E d))) (M : MappedMesh Ω) (hUΩ : U ≤ Ω)
    (index : simplicialTopCells N.complex → Fin M.n)
    (hcell : ∀ s, (M.T (index s)).cell=simplicialTopCellHull N.complex s)
    (haffine : ∀ s, M.WholeMapAffine (index s)) (u : (M.pkStage k).V) :
    ∃ p : matchedLocalPk (fun _ : simplicialTopCells N.complex => k)
        (simplicialTopCellHull N.complex),
      (∀ s, H01_value Ω u.val =ᵐ[volume.restrict (simplicialTopCellHull N.complex s)]
        (p.val s).val) ∧
      ∀ s x, x ∈ simplicialTopCellHull N.complex s →
        |(p.val s).val x| ≤ (physicalEssentialSup Ω u.val).toReal := by
  have hex (s : simplicialTopCells N.complex) : ∃ p : totalDegreeSpace d k,
      H01_value Ω u.val =ᵐ[volume.restrict (simplicialTopCellHull N.complex s)] p.val := by
    simpa only [hcell s] using mappedAffineCell_polynomial M u (index s) (haffine s)
  choose p hp using hex
  obtain ⟨q,hq,hrep⟩ := affinePatch_matched_from_representatives N hconv u.val p hp
  refine ⟨q,hrep,?_⟩
  intro s x hx
  exact H01_polynomial_abs_le_essentialSup Ω u.val (q.val s).property
    (simplicialTopCellHull_measurableSet N.complex s)
    (affineTopCell_subset_closure_interior N.complex s)
    ((N.interior_fit s).trans hUΩ) (hrep s) ((M.pkStage k).supFinite u) hx

/-- The genuine zero-extended dual belongs to the entire mapped trial
space. The hypotheses are geometric: each global cell is one complete
local affine cell or misses the actual local open set. -/
theorem mapped_affinePatch_zeroExtension_mem (N : BoundaryFittedMesh U)
    (M : MappedMesh Ω) (hUΩ : U ≤ Ω)
    (hdichotomy : ∀ i : Fin M.n,
      (∃ s : simplicialTopCells N.complex,
        (M.T i).cell=simplicialTopCellHull N.complex s ∧ M.WholeMapAffine i) ∨
      Disjoint (M.T i).cell (U : Set (E d)))
    (z : simplicialFullPk U k N.complex) :
    H01_inclusion hUΩ (z : H01 U) ∈ (M.pkStage k).V := by
  apply (mem_fullMappedP_iff Ω (fun _ => k) M.T _).mpr
  intro i
  rcases hdichotomy i with ⟨s,hcell,ha⟩ | hmiss
  · obtain ⟨c,hc⟩ := (mem_simplicialFullPk_iff U k N.complex (z : H01 U)).mp
      z.property s.val s.property.1 s.property.2
    have hpoly : evalPolynomial c ∘ chartEquiv M i ha ∈ totalDegreeSpace d k :=
      totalDegree_comp_affine ⟨c,rfl⟩ (chartEquiv M i ha).toAffineMap
    obtain ⟨a,ha'⟩ := (mem_totalDegreeSpace_iff _).mp hpoly
    refine ⟨a,?_⟩
    have hrep : H01_value U (z : H01 U) =ᵐ[volume.restrict (M.T i).cell]
        evalPolynomial c := by simpa only [hcell,simplicialTopCellHull] using hc
    filter_upwards [hrep,ae_restrict_mem (M.T i).compactCell.measurableSet] with x hx hxi
    change H01_value U (z : H01 U) x=evalPolynomial a ((M.T i).inverse x)
    rw [hx,ha',Function.comp_apply,chartEquiv_inverse M i ha hxi]
    rw [(chartEquiv M i ha).apply_symm_apply]
  · refine ⟨0,?_⟩
    filter_upwards [ae_restrict_of_ae (H01_zero_outside U (z : H01 U).property).1,
      ae_restrict_mem (M.T i).compactCell.measurableSet] with x hx hxi
    change H01_value U (z : H01 U) x=evalPolynomial (0 : Coefficients d k) ((M.T i).inverse x)
    rw [show H01_value U (z : H01 U) x = 0 from hx (fun hxU => (Set.disjoint_left.mp hmiss) hxi hxU)]
    simp [evalPolynomial]

def mappedAffinePatchZeroExtension (N : BoundaryFittedMesh U)
    (M : MappedMesh Ω) (hUΩ : U ≤ Ω)
    (hdichotomy : ∀ i : Fin M.n,
      (∃ s : simplicialTopCells N.complex,
        (M.T i).cell=simplicialTopCellHull N.complex s ∧ M.WholeMapAffine i) ∨
      Disjoint (M.T i).cell (U : Set (E d))) :
    simplicialFullPk U k N.complex →ₗ[ℝ] (M.pkStage k).V where
  toFun z := ⟨H01_inclusion hUΩ (z : H01 U),
    mapped_affinePatch_zeroExtension_mem N M hUΩ hdichotomy z⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Every global mapped probe is tested against the same zero-extended
dual. The free local estimate is on the complete matched space. -/
theorem mapped_affinePatch_freeReaction (N : BoundaryFittedMesh U)
    (hconv : Convex ℝ (U : Set (E d))) (M : MappedMesh Ω) (hUΩ : U ≤ Ω)
    (index : simplicialTopCells N.complex → Fin M.n)
    (hcell : ∀ s, (M.T (index s)).cell=simplicialTopCellHull N.complex s)
    (haffine : ∀ s, M.WholeMapAffine (index s)) (z : H01 U) (C : ℝ)
    (hreact : ∀ p : matchedLocalPk (fun _ : simplicialTopCells N.complex => k)
        (simplicialTopCellHull N.complex), ∀ B : ℝ, 0≤B →
      (∀ s x, x ∈ simplicialTopCellHull N.complex s → |(p.val s).val x| ≤ B) →
        |affineLocalPairing N p z| ≤ C*B)
    (u : (M.pkStage k).V) :
    |H01_dirichlet Ω u.val (H01_inclusion hUΩ z)| ≤
      C*(physicalEssentialSup Ω u.val).toReal := by
  obtain ⟨p,hp,hbound⟩ := mapped_restrict_affinePatch N hconv M hUΩ index hcell haffine u
  rw [← affineLocalPairing_eq_dirichlet N hUΩ u.val z p hp]
  exact hreact p _ ENNReal.toReal_nonneg hbound

end RitzPk.Completion.Public.AvailableHost
