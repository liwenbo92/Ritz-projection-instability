import RitzPk.Completion.Public.IntrinsicHostConstruction
import RitzPk.Completion.Public.AvailableHostFaceRestriction
import RitzPk.Completion.Core.AffineTestInterpolation

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.IntrinsicNodal
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set Metric MeasureTheory Filter
open scoped Classical BigOperators NNReal ENNReal Distributions Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Equal physical vertex faces have the same nodal trace, even though
the original charts need not specify a compatible face parametrization. -/
theorem nodal_eqOn_equal_faces
    (b c : AffineBasis (Fin (d+1)) ℝ (E d)) (f : E d → ℝ)
    (s t : Finset (Fin (d+1)))
    (hface : convexHull ℝ (b '' (s : Set (Fin (d+1)))) =
      convexHull ℝ (c '' (t : Set (Fin (d+1))))) :
    EqOn (nodal b (f ∘ b)) (nodal c (f ∘ c))
      (convexHull ℝ (b '' (s : Set (Fin (d+1))))) := by
  have hid : BijOn (AffineMap.id ℝ (E d))
      (convexHull ℝ (b '' (s : Set (Fin (d+1)))))
      (convexHull ℝ (c '' (t : Set (Fin (d+1))))) := by
    rw [← hface]
    exact ⟨fun _ hx => hx,fun _ _ _ _ h => h,fun x hx => ⟨x,hx,rfl⟩⟩
  apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
  rintro _ ⟨i,hi,rfl⟩
  obtain ⟨j,_,he⟩ := AvailableHost.affine_face_vertex b c s t
    (AffineMap.id ℝ (E d)) hid i hi
  change b i=c j at he
  rw [nodal_vertex,Function.comp_apply,he,nodal_vertex,Function.comp_apply]

/-- One physical affine piece, or the actual zero affine map on a
nonaffine cell. This definition does not alter the supplied cell chart. -/
def piece (M : MappedMesh Ω) (f : E d → ℝ) (i : Fin M.n) : E d →ᵃ[ℝ] ℝ :=
  if ha : M.WholeMapAffine i then
    nodal (AvailableHost.physicalBasis M i ha) (f ∘ AvailableHost.physicalBasis M i ha)
  else AffineMap.const ℝ (E d) 0

theorem piece_of_affine (M : MappedMesh Ω) (f : E d → ℝ) (i : Fin M.n)
    (ha : M.WholeMapAffine i) :
    piece M f i = nodal (AvailableHost.physicalBasis M i ha)
      (f ∘ AvailableHost.physicalBasis M i ha) := by
  simp only [piece,dif_pos ha]

theorem piece_of_nonaffine (M : MappedMesh Ω) (f : E d → ℝ) (i : Fin M.n)
    (ha : ¬ M.WholeMapAffine i) : piece M f i = AffineMap.const ℝ (E d) 0 := by
  simp only [piece,dif_neg ha]

/-- A nonzero vertex value puts its whole actual cell in the support
thickening whenever the mesh maximum is small enough. -/
theorem active_cell_subset_thickening (M : MappedMesh Ω) (f : E d → ℝ)
    {δ : ℝ} (hmax : M.maxDiameter ≤ δ) (i : Fin M.n) (ha : M.WholeMapAffine i)
    (j : Fin (d+1)) (hj : f (AvailableHost.physicalBasis M i ha j) ≠ 0) :
    (M.T i).cell ⊆ cthickening δ (tsupport f) := by
  intro x hx
  let z := AvailableHost.physicalBasis M i ha j
  have hz : z ∈ (M.T i).cell := by
    rw [← AvailableHost.physicalBasis_hull M i ha]
    exact subset_convexHull ℝ _ (mem_range_self j)
  apply mem_cthickening_of_dist_le x z δ (tsupport f) (subset_closure hj)
  exact (Metric.dist_le_diam_of_mem (M.T i).compactCell.isBounded hx hz).trans
    ((IntrinsicHost.cell_diameter_le_maximum M i).trans hmax)

section LocalAssembly
variable (M : MappedMesh Ω) (f : E d → ℝ) (K : Set (E d))
  (hnear : ∀ i : Fin M.n, (M.T i).cell ∩ K ≠ ∅ → M.WholeMapAffine i)
  (hstar : ∀ (i : Fin M.n) (ha : M.WholeMapAffine i) (j : Fin (d+1)),
    f (AvailableHost.physicalBasis M i ha j) ≠ 0 → (M.T i).cell ⊆ K)

include hnear in
theorem nonaffine_avoids (i : Fin M.n) (ha : ¬ M.WholeMapAffine i)
    {x : E d} (hx : x ∈ (M.T i).cell) : x ∉ K := by
  intro hxK
  exact ha (hnear i (show ((M.T i).cell ∩ K).Nonempty from ⟨x,hx,hxK⟩).ne_empty)

include hstar in
/-- The physical nodal polynomial vanishes outside its active support
neighborhood. This statement also includes the nonaffine zero pieces. -/
theorem piece_zero_outside (i : Fin M.n) {x : E d}
    (hx : x ∈ (M.T i).cell) (hxK : x ∉ K) : piece M f i x = 0 := by
  by_cases ha : M.WholeMapAffine i
  · have hz (j : Fin (d+1)) : f (AvailableHost.physicalBasis M i ha j) = 0 := by
      by_contra h
      exact hxK (hstar i ha j h hx)
    rw [piece_of_affine M f i ha,nodal_apply]
    simp only [Function.comp_apply,hz,smul_zero,Finset.sum_const_zero]
  · simp only [piece_of_nonaffine M f i ha,AffineMap.const_apply]

include hnear hstar in
/-- Both affine pieces agree on the actual whole shared face. Across a
nonaffine cell the same active-star argument gives exact zero. -/
theorem pieces_agree (hface : M.FaceToFace) (i j : Fin M.n)
    {x : E d} (hi : x ∈ (M.T i).cell) (hj : x ∈ (M.T j).cell) :
    piece M f i x = piece M f j x := by
  by_cases hij : i=j
  · subst j
    rfl
  by_cases hai : M.WholeMapAffine i
  · by_cases haj : M.WholeMapAffine j
    · obtain ⟨s,t,hs,ht⟩ := hface i j hij
      have hfaces : convexHull ℝ (AvailableHost.physicalBasis M i hai ''
            (s : Set (Fin (d+1)))) =
          convexHull ℝ (AvailableHost.physicalBasis M j haj ''
            (t : Set (Fin (d+1)))) := by
        rw [AvailableHost.physicalBasis_face,AvailableHost.physicalBasis_face]
        exact hs.symm.trans ht
      rw [piece_of_affine M f i hai,piece_of_affine M f j haj]
      apply nodal_eqOn_equal_faces _ _ f s t hfaces
      rw [AvailableHost.physicalBasis_face,← hs]
      exact ⟨hi,hj⟩
    · have hxK := nonaffine_avoids M K hnear j haj hj
      simp only [piece_zero_outside M f K hstar i hi hxK,
        piece_of_nonaffine M f j haj,AffineMap.const_apply]
  · by_cases haj : M.WholeMapAffine j
    · have hxK := nonaffine_avoids M K hnear i hai hi
      simp only [piece_of_nonaffine M f i hai,
        piece_zero_outside M f K hstar j hj hxK,AffineMap.const_apply]
    · rw [piece_of_nonaffine M f i hai,piece_of_nonaffine M f j haj]

def interpolant (M : MappedMesh Ω) (f : E d → ℝ) (x : E d) : ℝ :=
  if h : ∃ i : Fin M.n, x ∈ (M.T i).cell then piece M f h.choose x else 0

include hnear hstar in
theorem interpolant_on_cell (hface : M.FaceToFace) (i : Fin M.n) :
    EqOn (interpolant M f) (piece M f i) (M.T i).cell := by
  intro x hx
  unfold interpolant
  split_ifs with h
  · exact pieces_agree M f K hnear hstar hface h.choose i h.choose_spec hx
  · exact (h ⟨i,hx⟩).elim

include hstar in
theorem interpolant_zero_outside : EqOn (interpolant M f) 0 Kᶜ := by
  intro x hx
  unfold interpolant
  split_ifs with h
  · exact piece_zero_outside M f K hstar h.choose h.choose_spec hx
  · rfl

include hnear hstar in
theorem interpolant_continuous (hface : M.FaceToFace) (hKΩ : K ⊆ (Ω : Set (E d))) :
    Continuous (interpolant M f) := by
  let U := ⋃ i : Fin M.n, (M.T i).cell
  have hfinite := locallyFinite_of_finite (fun i : Fin M.n => (M.T i).cell)
  have hU : IsClosed U := hfinite.isClosed_iUnion (fun i => (M.T i).compactCell.isClosed)
  have hcU : ContinuousOn (interpolant M f) U :=
    hfinite.continuousOn_iUnion (fun i => (M.T i).compactCell.isClosed)
      (fun i => (piece M f i).continuous_of_finiteDimensional.continuousOn.congr
        (interpolant_on_cell M f K hnear hstar hface i))
  have hcext : ContinuousOn (interpolant M f) (Ω : Set (E d))ᶜ :=
    continuousOn_const.congr ((interpolant_zero_outside M f K hstar).mono
      (compl_subset_compl.mpr hKΩ))
  have hcover : U ∪ (Ω : Set (E d))ᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ (Ω : Set (E d))
    · obtain ⟨i,hi⟩ := IntrinsicHost.cell_through_point M hx
      exact Or.inl (mem_iUnion.mpr ⟨i,hi⟩)
    · exact Or.inr hx
  rw [← continuousOn_univ,← hcover,
    continuousOn_union_iff_of_isClosed hU Ω.isOpen.isClosed_compl]
  exact ⟨hcU,hcext⟩

include hnear hstar in
theorem interpolant_lipschitz (hface : M.FaceToFace) (hKΩ : K ⊆ (Ω : Set (E d))) :
    ∃ C : ℝ≥0, LipschitzWith C (interpolant M f) := by
  let a : Option (Fin M.n) → E d →ᴬ[ℝ] ℝ
    | none => ⟨AffineMap.const ℝ (E d) 0,continuous_const⟩
    | some i => ⟨piece M f i,(piece M f i).continuous_of_finiteDimensional⟩
  obtain ⟨C,hC⟩ := RitzMain.Geometry.Suspension.finiteAffineSelection_lipschitzOn_convex
    a (convex_univ : Convex ℝ (univ : Set (E d)))
    (interpolant_continuous M f K hnear hstar hface hKΩ).continuousOn (by
      intro x _
      unfold interpolant
      split_ifs with h
      · exact ⟨some h.choose,rfl⟩
      · exact ⟨none,rfl⟩)
  exact ⟨C,lipschitzOnWith_univ.mp hC⟩

include hnear hstar in
/-- Every original cell receives its own genuine reference P1
coefficients. On affine cells these come from composition with the
original whole affine chart; on other cells they are literally zero. -/
theorem exists_fullMappedP1_interpolant (hface : M.FaceToFace)
    (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (E d))) :
    ∃ u : (M.pkStage 1).V,
      (H01_value Ω u.val : E d → ℝ) =ᵐ[volume] interpolant M f := by
  obtain ⟨C,hC⟩ := interpolant_lipschitz M f K hnear hstar hface hKΩ
  have hs : tsupport (interpolant M f) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hxK
    exact hx (interpolant_zero_outside M f K hstar hxK)
  have hcs : HasCompactSupport (interpolant M f) :=
    hK.of_isClosed_subset isClosed_closure hs
  obtain ⟨u,hu,_⟩ := exists_H01_of_compactLipschitz hC hcs Ω (hs.trans hKΩ)
  have hP : u ∈ (M.pkStage 1).V := by
    apply (mem_fullMappedP_iff Ω (fun _ : Fin M.n => 1) M.T u).mpr
    intro i
    by_cases ha : M.WholeMapAffine i
    · let e := AvailableHost.chartEquiv M i ha
      let p := (piece M f i).comp e.toAffineMap
      obtain ⟨c,hc⟩ := (mem_totalDegreeSpace_iff _).mp (affineMap_mem_totalDegree_one p)
      refine ⟨c,(hu.filter_mono (ae_mono Measure.restrict_le_self)).trans ?_⟩
      apply (ae_restrict_iff' (M.T i).compactCell.measurableSet).mpr
      exact Eventually.of_forall (fun x hx => by
        rw [interpolant_on_cell M f K hnear hstar hface i hx]
        change piece M f i x = evalPolynomial c ((M.T i).inverse x)
        rw [show evalPolynomial c=(p : E d → ℝ) from hc]
        change piece M f i x = piece M f i (e ((M.T i).inverse x))
        rw [← AvailableHost.chartEquiv_forward M i ha ((M.T i).mapsInverse hx),
          (M.T i).rightInverse hx])
    · refine ⟨0,(hu.filter_mono (ae_mono Measure.restrict_le_self)).trans ?_⟩
      apply (ae_restrict_iff' (M.T i).compactCell.measurableSet).mpr
      exact Eventually.of_forall (fun x hx => by
        rw [interpolant_on_cell M f K hnear hstar hface i hx,piece_of_nonaffine M f i ha]
        simp [MappedCell.physicalPolynomial,evalPolynomial])
  exact ⟨⟨u,hP⟩,hu⟩

end LocalAssembly
end RitzPk.Completion.Public.IntrinsicNodal
