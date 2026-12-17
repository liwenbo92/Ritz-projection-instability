import RitzPk.Completion.Core.Domains
import RitzPk.Completion.Public.AvailableHostFaceRestriction
import RitzPk.Polynomial.SemanticExamples
import RitzMain.Geometry.AffineInterpolation
import RitzMain.Realization.CompactLipschitzH01
import RitzMain.Realization.CappedFiniteSelectionLipschitz
import Mathlib.Topology.MetricSpace.Lipschitz

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.CompatibleNodal
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set Metric MeasureTheory Filter
open scoped Classical BigOperators NNReal ENNReal Distributions Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def referenceBasis (M : MappedMesh Ω) (i : Fin M.n) :
    AffineBasis (Fin (d+1)) ℝ (E d) :=
  ⟨M.vertices i, M.independent i,
    (M.independent i).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [E])⟩

theorem referenceBasis_hull (M : MappedMesh Ω) (i : Fin M.n) :
    convexHull ℝ (range (referenceBasis M i)) = (M.T i).refCell :=
  (M.refSimplex i).symm

theorem reference_vertex_mem (M : MappedMesh Ω) (i : Fin M.n) (a : Fin (d+1)) :
    M.vertices i a ∈ (M.T i).refCell := by
  rw [M.refSimplex i]
  exact subset_convexHull ℝ _ (mem_range_self a)

def physicalVertex (M : MappedMesh Ω) (i : Fin M.n) (a : Fin (d+1)) : E d :=
  (M.T i).forward (M.vertices i a)

theorem physicalVertex_mem (M : MappedMesh Ω) (i : Fin M.n) (a : Fin (d+1)) :
    physicalVertex M i a ∈ (M.T i).cell :=
  (M.T i).mapsForward (reference_vertex_mem M i a)

def referencePiece (M : MappedMesh Ω) (f : E d → ℝ) (i : Fin M.n) :
    E d →ᵃ[ℝ] ℝ :=
  nodal (referenceBasis M i) (f ∘ physicalVertex M i)

def piece (M : MappedMesh Ω) (f : E d → ℝ) (i : Fin M.n) : E d → ℝ :=
  referencePiece M f i ∘ (M.T i).inverse

theorem referencePiece_vertex (M : MappedMesh Ω) (f : E d → ℝ)
    (i : Fin M.n) (a : Fin (d+1)) :
    referencePiece M f i (M.vertices i a) = f (physicalVertex M i a) :=
  nodal_vertex _ _ a

theorem referenceFace_subset (M : MappedMesh Ω) (i : Fin M.n)
    (s : Finset (Fin (d+1))) : M.referenceFace i s ⊆ (M.T i).refCell := by
  rw [M.refSimplex i]
  exact convexHull_mono (image_subset_range _ _)

theorem pieces_agree_mesh (M : MappedMesh Ω) (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    (f : E d → ℝ)
    (i j : Fin M.n) {x : E d}
    (hi : x ∈ (M.T i).cell) (hj : x ∈ (M.T j).cell) :
    piece M f i x = piece M f j x := by
  by_cases hij : i=j
  · subst j
    rfl
  obtain ⟨s,t,hs,ht⟩ := hf i j hij
  obtain ⟨A,hA,hmap⟩ := hc i j hij s t hs.symm ht.symm
  have heq : EqOn (referencePiece M f i)
      ((referencePiece M f j).comp A) (M.referenceFace i s) := by
    apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨b,hb,hab⟩ := Public.AvailableHost.affine_face_vertex
      (referenceBasis M i) (referenceBasis M j) s t A hA a ha
    have hface : M.vertices i a ∈ M.referenceFace i s :=
      subset_convexHull ℝ _ (mem_image_of_mem _ ha)
    have hphysical : physicalVertex M i a = physicalVertex M j b := by
      exact (hmap hface).symm.trans (congrArg (M.T j).forward hab)
    change referencePiece M f i (M.vertices i a) =
      referencePiece M f j (A (M.vertices i a))
    change A (M.vertices i a) = M.vertices j b at hab
    rw [referencePiece_vertex,hab,referencePiece_vertex,hphysical]
  have hxface : x ∈ M.physicalFace i s := hs ▸ ⟨hi,hj⟩
  obtain ⟨ξ,hξ,hξx⟩ := hxface
  have hξref := referenceFace_subset M i s hξ
  have hAref := referenceFace_subset M j t (hA.mapsTo hξ)
  have hiinv : (M.T i).inverse x = ξ := by
    rw [← hξx,(M.T i).leftInverse hξref]
  have hjinv : (M.T j).inverse x = A ξ := by
    rw [← hξx,← hmap hξ,Function.comp_apply,(M.T j).leftInverse hAref]
  simpa only [piece,Function.comp_apply,hiinv,hjinv,AffineMap.comp_apply] using heq hξ

theorem pieces_agree (R : FixedRealization Ω) (f : E d → ℝ)
    (i j : Fin R.mesh.n) {x : E d}
    (hi : x ∈ (R.mesh.T i).cell) (hj : x ∈ (R.mesh.T j).cell) :
    piece R.mesh f i x = piece R.mesh f j x := by
  exact pieces_agree_mesh R.mesh R.faceToFace R.compatible f i j hi hj

theorem inverse_lipschitzOn (R : FixedRealization Ω) (i : Fin R.mesh.n) :
    LipschitzOnWith (Real.toNNReal (R.chartBound i))
      (R.mesh.T i).inverse (R.mesh.T i).cell := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have h := (R.chartBiLipschitz i).2 _ ((R.mesh.T i).mapsInverse hx)
    _ ((R.mesh.T i).mapsInverse hy)
  rw [(R.mesh.T i).rightInverse hx,(R.mesh.T i).rightInverse hy] at h
  rw [Real.coe_toNNReal _ (R.chartBiLipschitz i).1.le]
  exact (div_le_iff₀ (R.chartBiLipschitz i).1).mp h.1 |>.trans_eq (mul_comm _ _)

theorem referencePiece_lipschitz (M : MappedMesh Ω) (f : E d → ℝ)
    (i : Fin M.n) : LipschitzWith
      ‖nodalDerivative (referenceBasis M i) (f ∘ physicalVertex M i)‖₊
      (referencePiece M f i) := by
  let a := nodalContinuous (referenceBasis M i) (f ∘ physicalVertex M i)
  change LipschitzWith ‖a.contLinear‖₊ (a : E d → ℝ)
  rw [a.decomp]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Pi.add_apply,Function.const_apply,dist_add_right] using
    a.contLinear.lipschitz.dist_le_mul x y

theorem piece_lipschitzOn (R : FixedRealization Ω) (f : E d → ℝ)
    (i : Fin R.mesh.n) : ∃ C : ℝ≥0,
      LipschitzOnWith C (piece R.mesh f i) (R.mesh.T i).cell := by
  refine ⟨_,(referencePiece_lipschitz R.mesh f i).comp_lipschitzOnWith
    (inverse_lipschitzOn R i)⟩

theorem cell_diameter_le_maximum (M : MappedMesh Ω) (i : Fin M.n) :
    diam (M.T i).cell ≤ M.maxDiameter :=
  le_csSup M.diameterValues_finite.bddAbove (mem_range_self i)

theorem active_cell_subset_thickening (M : MappedMesh Ω) (f : E d → ℝ)
    {δ : ℝ} (hmax : M.maxDiameter ≤ δ) (i : Fin M.n) (a : Fin (d+1))
    (ha : f (physicalVertex M i a) ≠ 0) :
    (M.T i).cell ⊆ cthickening δ (tsupport f) := by
  intro x hx
  apply mem_cthickening_of_dist_le x (physicalVertex M i a) δ (tsupport f)
    (subset_closure ha)
  exact (dist_le_diam_of_mem (M.T i).compactCell.isBounded hx
    (physicalVertex_mem M i a)).trans ((cell_diameter_le_maximum M i).trans hmax)

def interpolant (M : MappedMesh Ω) (f : E d → ℝ) (x : E d) : ℝ :=
  if h : ∃ i : Fin M.n, x ∈ (M.T i).cell then piece M f h.choose x else 0

theorem interpolant_on_cell (R : FixedRealization Ω) (f : E d → ℝ)
    (i : Fin R.mesh.n) : EqOn (interpolant R.mesh f) (piece R.mesh f i)
      (R.mesh.T i).cell := by
  intro x hx
  unfold interpolant
  split_ifs with h
  · exact pieces_agree R f h.choose i h.choose_spec hx
  · exact (h ⟨i,hx⟩).elim

section Supported
variable (R : FixedRealization Ω) (f : E d → ℝ) (K : Set (E d))
  (hstar : ∀ (i : Fin R.mesh.n) (a : Fin (d+1)),
    f (physicalVertex R.mesh i a) ≠ 0 → (R.mesh.T i).cell ⊆ K)

include hstar in
theorem piece_zero_outside (i : Fin R.mesh.n) {x : E d}
    (hx : x ∈ (R.mesh.T i).cell) (hxK : x ∉ K) : piece R.mesh f i x = 0 := by
  have hz (a : Fin (d+1)) : f (physicalVertex R.mesh i a) = 0 := by
    by_contra h
    exact hxK (hstar i a h hx)
  simp only [piece,Function.comp_apply,referencePiece,nodal_apply,hz,
    smul_zero,Finset.sum_const_zero]

include hstar in
theorem interpolant_zero_outside : EqOn (interpolant R.mesh f) 0 Kᶜ := by
  intro x hx
  unfold interpolant
  split_ifs with h
  · exact piece_zero_outside R f K hstar h.choose h.choose_spec hx
  · rfl

include hstar in
theorem interpolant_continuous (hKΩ : K ⊆ (Ω : Set (E d))) :
    Continuous (interpolant R.mesh f) := by
  let U := ⋃ i : Fin R.mesh.n, (R.mesh.T i).cell
  have hfinite := locallyFinite_of_finite (fun i : Fin R.mesh.n => (R.mesh.T i).cell)
  have hU : IsClosed U := hfinite.isClosed_iUnion (fun i => (R.mesh.T i).compactCell.isClosed)
  have hcU : ContinuousOn (interpolant R.mesh f) U :=
    hfinite.continuousOn_iUnion (fun i => (R.mesh.T i).compactCell.isClosed)
      (fun i => (nodal_continuous (referenceBasis R.mesh i)
        (f ∘ physicalVertex R.mesh i)).comp_continuousOn (R.mesh.T i).inverseCont
          |>.congr (interpolant_on_cell R f i))
  have hcext : ContinuousOn (interpolant R.mesh f) (Ω : Set (E d))ᶜ :=
    continuousOn_const.congr ((interpolant_zero_outside R f K hstar).mono
      (compl_subset_compl.mpr hKΩ))
  have hcover : U ∪ (Ω : Set (E d))ᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ (Ω : Set (E d))
    · exact Or.inl (by
        change x ∈ ⋃ i, (R.mesh.T i).cell
        rw [← R.mesh.cover]
        exact subset_closure hx)
    · exact Or.inr hx
  rw [← continuousOn_univ,← hcover,
    continuousOn_union_iff_of_isClosed hU Ω.isOpen.isClosed_compl]
  exact ⟨hcU,hcext⟩

include hstar in
theorem interpolant_lipschitz (hKΩ : K ⊆ (Ω : Set (E d))) :
    ∃ C : ℝ≥0, LipschitzWith C (interpolant R.mesh f) := by
  choose L hL using fun i => piece_lipschitzOn R f i
  choose g hg hge using fun i => (hL i).extend_real
  let C : ℝ≥0 := ∑ i, L i
  let a : Option (Fin R.mesh.n) → E d → ℝ
    | none => fun _ => 0
    | some i => g i
  have ha : ∀ i, LipschitzWith C (a i) := by
    rintro (_ | i)
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      simp only [a,dist_self]
      positivity
    · exact (hg i).weaken (Finset.single_le_sum (fun j _ => (show 0 ≤ L j from zero_le)) (Finset.mem_univ i))
  have hselection : ∀ x ∈ (univ : Set (E d)),
      ∃ i, interpolant R.mesh f x = a i x := by
    intro x _
    unfold interpolant
    split_ifs with h
    · exact ⟨some h.choose,hge h.choose h.choose_spec⟩
    · exact ⟨none,rfl⟩
  refine ⟨C,lipschitzOnWith_univ.mp ?_⟩
  exact RitzMain.Geometry.Suspension.finiteScalarSelection_lipschitzOn_convex
    convex_univ (interpolant_continuous R f K hstar hKΩ).continuousOn ha hselection

include hstar in
theorem interpolant_tsupport_subset (hK : IsClosed K) :
    tsupport (interpolant R.mesh f) ⊆ K := by
  apply closure_minimal _ hK
  intro x hx
  by_contra hxK
  exact hx (interpolant_zero_outside R f K hstar hxK)

include hstar in
/-- Actual H01 representative and actual gradient, in the unchanged full
mapped Pk space. The support and finite chart constants have been proved
before invoking the protected P1 compact-Lipschitz construction. -/
theorem exists_fullMappedPk_interpolant (k : ℕ) (hk : 1 ≤ k)
    (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (E d))) :
    ∃ u : (R.mesh.pkStage k).V,
      (H01_value Ω u.val : E d → ℝ) =ᵐ[volume] interpolant R.mesh f ∧
      (H01_gradient Ω u.val : E d → E d) =ᵐ[volume]
        gradient (interpolant R.mesh f) := by
  obtain ⟨C,hC⟩ := interpolant_lipschitz R f K hstar hKΩ
  have hs := interpolant_tsupport_subset R f K hstar hK.isClosed
  have hcs : HasCompactSupport (interpolant R.mesh f) :=
    hK.of_isClosed_subset isClosed_closure hs
  obtain ⟨u,hu,hDu⟩ := exists_H01_of_compactLipschitz hC hcs Ω (hs.trans hKΩ)
  have hP : u ∈ (R.mesh.pkStage k).V := by
    apply (mem_fullMappedP_iff Ω (fun _ : Fin R.mesh.n => k) R.mesh.T u).mpr
    intro i
    obtain ⟨c,hc⟩ := totalDegreeSpace_mono hk
      (affineMap_mem_totalDegree_one (referencePiece R.mesh f i))
    refine ⟨c,(hu.filter_mono (ae_mono Measure.restrict_le_self)).trans ?_⟩
    apply (ae_restrict_iff' (R.mesh.T i).compactCell.measurableSet).mpr
    exact Eventually.of_forall (fun x hx => by
      rw [interpolant_on_cell R f i hx]
      change referencePiece R.mesh f i ((R.mesh.T i).inverse x) =
        evalPolynomial c ((R.mesh.T i).inverse x)
      exact congrFun hc.symm _)
  exact ⟨⟨u,hP⟩,hu,hDu⟩

end Supported
end RitzPk.Completion.CompatibleNodal
