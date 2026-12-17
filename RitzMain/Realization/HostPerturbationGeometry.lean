import RitzMain.Realization.PiecewiseAffineComplexImage
import RitzMain.Geometry.PhysicalInradius

/-! Exact endpoint and physical metric transport under the ambient deformation. -/

set_option autoImplicit false
open Set Metric
open scoped Classical NNReal
noncomputable section

namespace RitzMain.Geometry.Collar
open RitzMain.Analysis.Sobolev RitzMain.Geometry.OrderedRefinement

variable {d : ℕ}

theorem simplexBasis_singleton_boundaryFace [NeZero d]
    (b : AffineBasis (Fin (d + 1)) ℝ (E d)) (i : Fin (d + 1)) :
    ({b i} : Finset (E d)) ∈ (simplexBoundaryComplex b).faces := by
  have hi : b i ∈ basisCellVertices b := by
    change b i ∈ (basisCellVertices b : Set (E d))
    rw [coe_basisCellVertices]
    exact mem_range_self i
  have hcard : (basisCellVertices b).card = d + 1 := by
    rw [← Set.ncard_coe_finset, coe_basisCellVertices, Set.ncard_range_of_injective b.ind.injective]
    simp
  have hproper : ({b i} : Finset (E d)) ≠ basisCellVertices b := by
    intro he
    have hh := congrArg Finset.card he
    rw [Finset.card_singleton, hcard] at hh
    exact NeZero.ne d (by omega)
  exact ⟨Finset.singleton_nonempty _, Finset.singleton_subset_iff.mpr hi, hproper⟩

theorem simplexBasis_vertex_frontier [NeZero d]
    (b : AffineBasis (Fin (d + 1)) ℝ (E d)) (i : Fin (d + 1)) :
    b i ∈ frontier (affineBasisHull b) := by
  have hs := simplexBasis_singleton_boundaryFace b i
  exact simplex_finset_vertex_face_subset_frontier b _ hs.2.1 hs.2.2
    (subset_convexHull ℝ _ (Finset.mem_singleton_self _))

theorem simplexBasisVertices_image (b b' : AffineBasis (Fin (d + 1)) ℝ (E d))
    {f : E d → E d} (hv : ∀ i, f (b i) = b' i) :
    (basisCellVertices b).image f = basisCellVertices b' := by
  apply Finset.coe_injective
  rw [Finset.coe_image, coe_basisCellVertices, coe_basisCellVertices]
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (hv i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨b i, mem_range_self i, hv i⟩

theorem simplexBoundaryFaces_image (b b' : AffineBasis (Fin (d + 1)) ℝ (E d))
    (f : E d ≃ₜ E d) (hv : ∀ i, f (b i) = b' i) :
    (fun s : Finset (E d) => s.image f) '' (simplexBoundaryComplex b).faces =
      (simplexBoundaryComplex b').faces := by
  have hV := simplexBasisVertices_image b b' hv
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨hs.1.image f, ?_, ?_⟩
    · rw [← hV]
      exact Finset.image_subset_image hs.2.1
    · intro heq
      exact hs.2.2 (Finset.image_injective f.injective (heq.trans hV.symm))
  · intro ht
    let s := t.image f.symm
    have hsimage : s.image f = t := by
      ext x
      simp [s]
    have hsV : s ⊆ basisCellVertices b := by
      apply (Finset.image_subset_image_iff f.injective).mp
      rw [hsimage, hV]
      exact ht.2.1
    have hsneq : s ≠ basisCellVertices b := by
      intro heq
      apply ht.2.2
      rw [← hsimage, heq, hV]
    exact ⟨s, ⟨ht.1.image f.symm, hsV, hsneq⟩, hsimage⟩

/-- Equal frontiers and an interior point in common identify two regular
closed bodies with connected interiors. -/
theorem eq_of_eq_frontier_of_preconnected_interiors {S T : Set (E d)}
    (hS : IsClosed S) (hT : IsClosed T)
    (hSdense : S ⊆ closure (interior S)) (hTdense : T ⊆ closure (interior T))
    (hSconn : IsPreconnected (interior S)) (hTconn : IsPreconnected (interior T))
    (hfront : frontier S = frontier T) (hcommon : (interior S ∩ interior T).Nonempty) :
    S = T := by
  have hsub {U V : Set (E d)} (hV : IsClosed V) (hc : IsPreconnected (interior U))
      (hf : frontier U = frontier V) (hUV : (interior U ∩ interior V).Nonempty) :
      interior U ⊆ interior V := by
    apply hc.subset_of_closure_inter_subset isOpen_interior hUV
    rintro x ⟨hxV, hxU⟩
    by_contra hx'
    have hxfront : x ∈ frontier V := by
      rw [hV.frontier_eq]
      exact ⟨closure_minimal interior_subset hV hxV, hx'⟩
    have hxfront' : x ∈ frontier U := hf.symm ▸ hxfront
    exact hxfront'.2 hxU
  have hEq : interior S = interior T :=
    Subset.antisymm (hsub hT hSconn hfront hcommon)
      (hsub hS hTconn hfront.symm (inter_comm _ _ ▸ hcommon))
  exact Subset.antisymm (hSdense.trans (hEq ▸ closure_minimal interior_subset hT))
    (hTdense.trans (hEq.symm ▸ closure_minimal interior_subset hS))

/-- Exact simplex carriers and exact outer boundary follow from the literal
boundary face images and the retained common interior point. -/
theorem piecewiseAffineHost_image_and_boundary
    (R : _root_.Geometry.SimplicialComplex ℝ (E d))
    (b b' : AffineBasis (Fin (d + 1)) ℝ (E d))
    (houter : restrictComplex R (frontier (affineBasisHull b)) = simplexBoundaryComplex b)
    (f : E d ≃ₜ E d) (ha : IsFaceAffine R f) (hv : ∀ i, f (b i) = b' i)
    (hcommon : ∃ x ∈ interior (affineBasisHull b), f x ∈ interior (affineBasisHull b')) :
    f '' affineBasisHull b = affineBasisHull b' ∧
      restrictComplex (piecewiseAffineComplexImage R f f.injective ha)
        (frontier (affineBasisHull b')) = simplexBoundaryComplex b' := by
  let B := restrictComplex R (frontier (affineBasisHull b))
  have hB : B ≤ R := fun _ hs => hs.1
  let B' := piecewiseAffineComplexImage B f f.injective (ha.mono hB)
  have hBspace : B.space = frontier (affineBasisHull b) := by
    change (restrictComplex R _).space = _
    rw [houter, simplexBoundaryComplex_space]
    rfl
  have hB' : B' = simplexBoundaryComplex b' := by
    have hfaces : B'.faces = (simplexBoundaryComplex b').faces := by
      change (fun s : Finset (E d) => s.image f) '' B.faces = _
      rw [show B = simplexBoundaryComplex b from houter]
      exact simplexBoundaryFaces_image b b' f hv
    exact _root_.Geometry.SimplicialComplex.ext hfaces
  have hfront : frontier (f '' affineBasisHull b) = frontier (affineBasisHull b') := by
    calc
      _ = f '' frontier (affineBasisHull b) := (f.image_frontier _).symm
      _ = f '' B.space := by rw [hBspace]
      _ = B'.space := (piecewiseAffineComplexImage_space B f f.injective (ha.mono hB)).symm
      _ = _ := by rw [hB', simplexBoundaryComplex_space]; rfl
  have himage : f '' affineBasisHull b = affineBasisHull b' := by
    apply eq_of_eq_frontier_of_preconnected_interiors
      ((affineBasisHull_isCompact b).image f.continuous).isClosed
      (affineBasisHull_isCompact b').isClosed
    · rw [← f.image_interior, ← f.image_closure]
      exact Set.image_mono (affineBasisHull_subset_closure_interior b)
    · exact affineBasisHull_subset_closure_interior b'
    · rw [← f.image_interior]
      exact (convex_convexHull ℝ (range b)).interior.isPreconnected.image f f.continuous.continuousOn
    · exact (convex_convexHull ℝ (range b')).interior.isPreconnected
    · exact hfront
    · obtain ⟨x, hx, hfx⟩ := hcommon
      rw [← f.image_interior]
      exact ⟨f x, ⟨x, hx, rfl⟩, hfx⟩
  refine ⟨himage, ?_⟩
  rw [← hfront, ← f.image_frontier, restrictComplex_piecewiseAffineComplexImage]
  exact hB'

/-- A half-Lipschitz displacement produces a global homeomorphism with
forward Lipschitz constant `3/2` and inverse Lipschitz constant `2`. -/
theorem exists_halfLipschitz_ambientHomeomorph [NeZero d] {e : E d → E d}
    (he : LipschitzWith (1 / 2 : ℝ≥0) e) :
    ∃ f : E d ≃ₜ E d, (∀ x, f x = x + e x) ∧
      LipschitzWith (1 + 1 / 2 : ℝ≥0) f ∧ LipschitzWith (2 : ℝ≥0) f.symm := by
  let θ : IsotopyTime := ⟨1, by constructor <;> norm_num⟩
  let f := ambientHomeomorph he (by norm_num) θ
  have hf (x : E d) : f x = x + e x := by simp [f, θ]
  refine ⟨f, hf, ?_, ?_⟩
  · have h : LipschitzWith (1 + 1 / 2 : ℝ≥0) (fun x : E d => x + e x) :=
      LipschitzWith.id.add he
    simpa only [← hf] using h
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    let u := f.symm x
    let v := f.symm y
    change dist u v ≤ ((2 : ℝ≥0) : ℝ) * dist x y
    have hx : u + e u = x := (hf u).symm.trans (f.apply_symm_apply x)
    have hy : v + e v = y := (hf v).symm.trans (f.apply_symm_apply y)
    have hvec : u - v = (x - y) - (e u - e v) := by
      calc
        _ = ((u + e u) - (v + e v)) - (e u - e v) := by abel
        _ = _ := by rw [hx, hy]
    have hbound : ‖u - v‖ ≤ ‖x - y‖ + ‖e u - e v‖ :=
      (congrArg norm hvec).le.trans (norm_sub_le _ _)
    have hd := he.norm_sub_le u v
    push_cast at hd ⊢
    simp only [dist_eq_norm]
    linarith

/-- Diameter and actual contained-ball inradius are stable under the global
bi-Lipschitz homeomorphism, uniformly over all actual cells. -/
theorem host_perturbation_diam_inradius [NeZero d]
    (f : E d ≃ₜ E d) (hf : LipschitzWith (1 + 1 / 2 : ℝ≥0) f)
    (hi : LipschitzWith (2 : ℝ≥0) f.symm) {S : Set (E d)}
    (hne : S.Nonempty) (hS : Bornology.IsBounded S) :
    Metric.diam S / 2 ≤ Metric.diam (f '' S) ∧
      Metric.diam (f '' S) ≤ (3 / 2 : ℝ) * Metric.diam S ∧
      physicalInradius S / 2 ≤ physicalInradius (f '' S) := by
  have hbounded := hf.isBounded_image hS
  have h1 := hf.diam_image_le S hS
  have h2 := hi.diam_image_le (f '' S) hbounded
  rw [← Set.image_comp] at h2
  simp only [Homeomorph.symm_comp_self, Set.image_id] at h2
  push_cast at h1 h2
  refine ⟨by linarith, by linarith, ?_⟩
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  apply csSup_le (inscribedRadii_nonempty hne)
  rintro r ⟨hr, c, hc⟩
  have hball : closedBall (f c) (r / 2) ⊆ f '' S := by
    intro z hz
    refine ⟨f.symm z, hc ?_, f.apply_symm_apply z⟩
    have hdist := hi.dist_le_mul z (f c)
    rw [f.symm_apply_apply] at hdist
    rw [mem_closedBall] at hz ⊢
    push_cast at hdist
    linarith
  have h := le_physicalInradius_of_closedBall hbounded (by positivity) hball
  linarith

end RitzMain.Geometry.Collar
