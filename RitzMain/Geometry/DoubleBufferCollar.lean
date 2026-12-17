import RitzMain.Geometry.CommonSubcomplexGluing
import RitzMain.Geometry.CollarInterfaceGluing
import RitzMain.Geometry.CollarLayerGeometry
import RitzMain.Geometry.MiddleOuterTrace
import RitzMain.Geometry.PrescribedAnnulusTriangulation

/-!
The actual double-buffer collar. The middle arrangement determines its own
two traces. Prescribed-end annulus triangulations then join those traces to
the two original ends. All cross-simplex intersections are derived from the
constructed common boundary subcomplexes. No collar, compatible triangulation,
or boundary-trace agreement is supplied as an input.
-/

set_option autoImplicit false
open Set
open scoped Pointwise

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The inner body is `P`, the intermediate outer body is `Q`, and the
original outer body is `2 • Q`. Strict nesting is geometric data; the later
scalar-fit application constructs it for the actual seed. Both original end
complexes are preserved literally, including their vertex sets. -/
theorem exists_double_buffer_collar [FiniteDimensional ℝ E]
    (V W : Finset E)
    (h0P : (0 : E) ∈ interior (convexHull ℝ (V : Set E)))
    (h0Q : (0 : E) ∈ interior (convexHull ℝ (W : Set E)))
    (hfit : (2 : ℝ) • convexHull ℝ (V : Set E) ⊆
      interior (convexHull ℝ (W : Set E)))
    (Ka Kb : _root_.Geometry.SimplicialComplex ℝ E)
    (hKaSpace : Ka.space = frontier (convexHull ℝ (V : Set E)))
    (hKbSpace : Kb.space = (2 : ℝ) • frontier (convexHull ℝ (W : Set E)))
    (hKa : Ka.faces.Finite) (hKb : Kb.faces.Finite)
    (hsuba : ∀ s ∈ Ka.faces, ∃ G ∈ properSupportingFaces (convexHull ℝ (V : Set E)),
      (s : Set E) ⊆ G)
    (hsubb : ∀ s ∈ Kb.faces, ∃ G ∈ properSupportingFaces (convexHull ℝ (W : Set E)),
      (s : Set E) ⊆ (2 : ℝ) • G) :
    ∃ C : _root_.Geometry.SimplicialComplex ℝ E,
      C.space = (2 : ℝ) • convexHull ℝ (W : Set E) \
        interior (convexHull ℝ (V : Set E)) ∧ C.faces.Finite ∧
      restrictComplex C (frontier (convexHull ℝ (V : Set E))) = Ka ∧
      restrictComplex C ((2 : ℝ) • frontier (convexHull ℝ (W : Set E))) = Kb ∧
      Ka ≤ C ∧ Kb ≤ C ∧
      C.vertices ∩ frontier (convexHull ℝ (V : Set E)) = Ka.vertices ∧
      C.vertices ∩ ((2 : ℝ) • frontier (convexHull ℝ (W : Set E))) = Kb.vertices := by
  classical
  let P := convexHull ℝ (V : Set E)
  let Q := convexHull ℝ (W : Set E)
  let A := (2 : ℝ) • P
  have hPA : P ⊆ A := self_subset_two_smul (convex_convexHull ℝ _) (interior_subset h0P)
  have hAQ : A ⊆ Q := hfit.trans interior_subset
  have hPQ : P ⊆ Q := hPA.trans hAQ
  obtain ⟨M, hMspace, hMfinite, _hMcell, hMsub⟩ :=
    exists_middle_arrangement_triangulation W V h0P (by norm_num : (0 : ℝ) < 2)
  let Bi := middleInnerTrace M V 2
  let Bo := middleOuterTrace W M
  have hBiSpace : Bi.space = frontier A :=
    middleInnerTrace_space W V h0P (by norm_num) hAQ M hMspace hMsub
  have hBiSpace' : Bi.space = (2 : ℝ) • frontier P := by
    rw [hBiSpace, frontier_smul_set P 2 (by norm_num)]
  have hBoSpace : Bo.space = frontier Q :=
    middleOuterTrace_space W h0Q M hMspace hfit
  have hBiFinite : Bi.faces.Finite := middleInnerTrace_finite_faces M V 2 hMfinite
  have hBoFinite : Bo.faces.Finite := middleOuterTrace_finite_faces W M hMfinite
  obtain ⟨I, hIspace, hIfinite, hIa, hIb, _hIcell, _hIsub, _hIva, _hIvb⟩ :=
    exists_prescribed_end_annulus_triangulation V h0P
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
      Ka Bi (by simpa only [one_smul] using hKaSpace) hBiSpace' hKa hBiFinite
      (by simpa only [one_smul] using hsuba)
      (middleInnerTrace_faces_subordinate W V h0P (by norm_num) M hMsub)
  have hIspace' : I.space = A \ interior P := by
    simpa only [homotheticAnnulus, one_smul] using hIspace
  have hIa' : restrictComplex I (frontier P) = Ka := by
    simpa only [one_smul] using hIa
  have hBiI : Bi ≤ I := le_of_restrictComplex_eq I Bi _ hIb
  have hBiM : Bi ≤ M := fun _ hs => hs.1
  have hIM : I.space ∩ M.space ⊆ Bi.space := by
    intro x hx
    rw [hBiSpace]
    rw [hIspace'] at hx
    rw [hMspace] at hx
    exact ⟨subset_closure hx.1.1, hx.2.2⟩
  let K := commonSubcomplexJoin I M Bi hBiI hBiM hIM
  have hKspace : K.space = Q \ interior P := by
    rw [commonSubcomplexJoin_space, hIspace', hMspace]
    exact inner_band_union_middle hPA hAQ
  have hKfinite : K.faces.Finite :=
    commonSubcomplexJoin_finite_faces I M Bi hBiI hBiM hIM hIfinite hMfinite
  have hBoK : Bo ≤ K := fun _ hs => Or.inr (middleOuterTrace_le W M hs)
  obtain ⟨O, hOspace, hOfinite, hOa, hOb, _hOcell, _hOsub, _hOva, _hOvb⟩ :=
    exists_prescribed_end_annulus_triangulation W h0Q
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
      Bo Kb (by simpa only [one_smul] using hBoSpace) hKbSpace hBoFinite hKb
      (by
        intro s hs
        simpa only [one_smul] using (middleOuterTrace_faces_subordinate W M hs)) hsubb
  have hOspace' : O.space = (2 : ℝ) • Q \ interior Q := by
    simpa only [homotheticAnnulus, one_smul] using hOspace
  have hOa' : restrictComplex O (frontier Q) = Bo := by
    simpa only [one_smul] using hOa
  have hBoO : Bo ≤ O := le_of_restrictComplex_eq O Bo _ hOa'
  have hKO : K.space ∩ O.space ⊆ Bo.space := by
    intro x hx
    rw [hBoSpace]
    rw [hKspace] at hx
    rw [hOspace'] at hx
    exact ⟨subset_closure hx.1.1, hx.2.2⟩
  let C := commonSubcomplexJoin K O Bo hBoK hBoO hKO
  have hCspace : C.space = (2 : ℝ) • Q \ interior P := by
    rw [commonSubcomplexJoin_space, hKspace, hOspace']
    exact inner_band_union_middle hPQ
      (self_subset_two_smul (convex_convexHull ℝ _) (interior_subset h0Q))
  have hPfrontA : frontier P ⊆ interior A :=
    frontier_subset_interior_two_smul (convex_convexHull ℝ _) h0P
  have hdMP : Disjoint M.space (frontier P) := by
    apply Set.disjoint_left.mpr
    intro x hxM hxP
    rw [hMspace] at hxM
    exact hxM.2 (hPfrontA hxP)
  have hdOP : Disjoint O.space (frontier P) := by
    apply Set.disjoint_left.mpr
    intro x hxO hxP
    rw [hOspace'] at hxO
    exact hxO.2 (hfit (interior_subset (hPfrontA hxP)))
  have hCa : restrictComplex C (frontier P) = Ka := by
    change restrictComplex (compatibleUnionComplex K O _) (frontier P) = Ka
    rw [compatibleUnionComplex_restrict_left_of_disjoint K O _ hdOP]
    change restrictComplex (compatibleUnionComplex I M _) (frontier P) = Ka
    rw [compatibleUnionComplex_restrict_left_of_disjoint I M _ hdMP, hIa']
  have hdKQ : Disjoint K.space ((2 : ℝ) • frontier Q) := by
    apply Set.disjoint_left.mpr
    rintro _ hxK ⟨y, hy, rfl⟩
    have hyQ : (2 : ℝ) • y ∈ Q := by rw [hKspace] at hxK; exact hxK.1
    have hh := half_smul_subset_interior (convex_convexHull ℝ (W : Set E)) h0Q
      (show (1 / 2 : ℝ) • ((2 : ℝ) • y) ∈ (1 / 2 : ℝ) • Q from ⟨_, hyQ, rfl⟩)
    have hyi : y ∈ interior Q := by norm_num [smul_smul] at hh; exact hh
    exact hy.2 hyi
  have hCb : restrictComplex C ((2 : ℝ) • frontier Q) = Kb := by
    change restrictComplex (compatibleUnionComplex K O _) ((2 : ℝ) • frontier Q) = Kb
    rw [compatibleUnionComplex_restrict_right_of_disjoint K O _ hdKQ, hOb]
  refine ⟨C, hCspace,
    commonSubcomplexJoin_finite_faces K O Bo hBoK hBoO hKO hKfinite hOfinite,
    hCa, hCb, le_of_restrictComplex_eq C Ka _ hCa, le_of_restrictComplex_eq C Kb _ hCb,
    ?_, ?_⟩
  · rw [← restrictComplex_vertices, hCa]
  · rw [← restrictComplex_vertices, hCb]

end
end RitzMain.Geometry.Collar
