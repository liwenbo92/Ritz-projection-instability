import RitzPk.Completion.Core.CompleteNodalFaces
import RitzPk.Completion.Core.CoordinateDefectBounds

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.FullMappedNodal
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set Metric MeasureTheory Filter
open scoped Classical BigOperators NNReal ENNReal Distributions Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def referencePiece (M : MappedMesh Ω) (k : ℕ) (f : E d → ℝ)
    (i : Fin M.n) : totalDegreeSpace d k :=
  latticeLift (CompatibleNodal.referenceBasis M i)
    (fun a : BaryIndex d k => f (PolynomialNodal.physicalNode M i a))

def piece (M : MappedMesh Ω) (k : ℕ) (f : E d → ℝ)
    (i : Fin M.n) : E d → ℝ :=
  (referencePiece M k f i).val ∘ (M.T i).inverse

theorem referencePiece_node (M : MappedMesh Ω) (k : ℕ) (hk : 0 < k)
    (f : E d → ℝ) (i : Fin M.n) (a : BaryIndex d k) :
    (referencePiece M k f i).val
      (latticeNode (CompatibleNodal.referenceBasis M i) a) =
        f (PolynomialNodal.physicalNode M i a) :=
  congrFun (latticeEval_lift (CompatibleNodal.referenceBasis M i) hk
    (fun a => f (PolynomialNodal.physicalNode M i a))) a

theorem referencePiece_contDiff (M : MappedMesh Ω) (k : ℕ) (f : E d → ℝ)
    (i : Fin M.n) : ContDiff ℝ ⊤ (referencePiece M k f i).val :=
  PolynomialNodal.top_polynomial (referencePiece M k f i).property

theorem piece_node (M : MappedMesh Ω) (k : ℕ) (hk : 0 < k)
    (f : E d → ℝ) (i : Fin M.n) (a : BaryIndex d k) :
    piece M k f i (PolynomialNodal.physicalNode M i a) =
      f (PolynomialNodal.physicalNode M i a) := by
  have hn : latticeNode (CompatibleNodal.referenceBasis M i) a ∈ (M.T i).refCell := by
    rw [← CompatibleNodal.referenceBasis_hull]
    exact latticeNode_mem _ hk a
  change (referencePiece M k f i).val
    ((M.T i).inverse ((M.T i).forward (latticeNode (CompatibleNodal.referenceBasis M i) a))) = _
  rw [(M.T i).leftInverse hn]
  exact referencePiece_node M k hk f i a

theorem pieces_agree (R : FixedRealization Ω) (k : ℕ) (hk : 0 < k)
    (f : E d → ℝ) (i j : Fin R.mesh.n) {x : E d}
    (hi : x ∈ (R.mesh.T i).cell) (hj : x ∈ (R.mesh.T j).cell) :
    piece R.mesh k f i x = piece R.mesh k f j x := by
  by_cases hij : i = j
  · subst j
    rfl
  obtain ⟨s,t,hs,ht⟩ := R.faceToFace i j hij
  obtain ⟨A,hA,hmap⟩ := R.compatible i j hij s t hs.symm ht.symm
  have hdata : EqOn (f ∘ (R.mesh.T i).forward)
      ((f ∘ (R.mesh.T j).forward) ∘ A) (R.mesh.referenceFace i s) := by
    intro ξ hξ
    exact congrArg f (hmap hξ).symm
  have heq := latticeLift_eqOn_affine_face
    (CompatibleNodal.referenceBasis R.mesh i)
    (CompatibleNodal.referenceBasis R.mesh j) hk s t A hA
    (f ∘ (R.mesh.T i).forward) (f ∘ (R.mesh.T j).forward) hdata
  have hxface : x ∈ R.mesh.physicalFace i s := hs ▸ ⟨hi,hj⟩
  obtain ⟨ξ,hξ,hξx⟩ := hxface
  have hξref := CompatibleNodal.referenceFace_subset R.mesh i s hξ
  have hAref := CompatibleNodal.referenceFace_subset R.mesh j t (hA.mapsTo hξ)
  have hiinv : (R.mesh.T i).inverse x = ξ := by
    rw [← hξx,(R.mesh.T i).leftInverse hξref]
  have hjinv : (R.mesh.T j).inverse x = A ξ := by
    rw [← hξx,← hmap hξ,Function.comp_apply,(R.mesh.T j).leftInverse hAref]
  simpa only [piece,Function.comp_apply,hiinv,hjinv,referencePiece,
    PolynomialNodal.physicalNode] using heq hξ

theorem referencePiece_lipschitzOn (M : MappedMesh Ω) (k : ℕ) (f : E d → ℝ)
    (i : Fin M.n) : ∃ C : ℝ≥0,
      LipschitzOnWith C (referencePiece M k f i).val (M.T i).refCell := by
  have hcompact : IsCompact (M.T i).refCell := by
    rw [M.refSimplex i]
    exact (finite_range (M.vertices i)).isCompact_convexHull ℝ
  have hconvex : Convex ℝ (M.T i).refCell := by
    rw [M.refSimplex i]
    exact convex_convexHull ℝ _
  have hpoly := referencePiece_contDiff M k f i
  obtain ⟨B,hB⟩ := hcompact.exists_bound_of_continuousOn
    (hpoly.continuous_fderiv (by simp)).continuousOn
  let C : ℝ := max B 0
  have hC : 0 ≤ C := le_max_right B 0
  refine ⟨Real.toNNReal C,hconvex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x _ => hpoly.differentiable (by simp) x) ?_⟩
  intro x hx
  change ‖fderiv ℝ (referencePiece M k f i).val x‖ ≤ (Real.toNNReal C : ℝ)
  rw [Real.coe_toNNReal _ hC]
  exact (hB x hx).trans (le_max_left B 0)

theorem piece_lipschitzOn (R : FixedRealization Ω) (k : ℕ) (f : E d → ℝ)
    (i : Fin R.mesh.n) : ∃ C : ℝ≥0,
      LipschitzOnWith C (piece R.mesh k f i) (R.mesh.T i).cell := by
  obtain ⟨L,hL⟩ := referencePiece_lipschitzOn R.mesh k f i
  let B : ℝ≥0 := Real.toNNReal (R.chartBound i)
  have hB : LipschitzOnWith B (R.mesh.T i).inverse (R.mesh.T i).cell :=
    CompatibleNodal.inverse_lipschitzOn R i
  refine ⟨L*B,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  calc
    dist (piece R.mesh k f i x) (piece R.mesh k f i y) ≤
        (L : ℝ)*dist ((R.mesh.T i).inverse x) ((R.mesh.T i).inverse y) :=
      hL.dist_le_mul _ ((R.mesh.T i).mapsInverse hx) _ ((R.mesh.T i).mapsInverse hy)
    _ ≤ (L : ℝ)*((B : ℝ)*dist x y) :=
      mul_le_mul_of_nonneg_left (hB.dist_le_mul x hx y hy) L.coe_nonneg
    _ = ((L*B : ℝ≥0) : ℝ)*dist x y := by rw [NNReal.coe_mul]; ring

/-- A nonzero value at ANY full degree-k node activates only a cell in
the physical diameter thickening of the actual support of f. -/
theorem active_cell_subset_thickening (M : MappedMesh Ω) (k : ℕ) (hk : 0 < k)
    (f : E d → ℝ) {δ : ℝ} (hmax : M.maxDiameter ≤ δ)
    (i : Fin M.n) (a : BaryIndex d k)
    (ha : f (PolynomialNodal.physicalNode M i a) ≠ 0) :
    (M.T i).cell ⊆ cthickening δ (tsupport f) := by
  intro x hx
  apply mem_cthickening_of_dist_le x (PolynomialNodal.physicalNode M i a) δ
    (tsupport f) (subset_closure ha)
  exact (dist_le_diam_of_mem (M.T i).compactCell.isBounded hx
    (PolynomialNodal.physicalNode_mem M i hk a)).trans
      ((CompatibleNodal.cell_diameter_le_maximum M i).trans hmax)

def interpolant (M : MappedMesh Ω) (k : ℕ) (f : E d → ℝ) (x : E d) : ℝ :=
  if h : ∃ i : Fin M.n, x ∈ (M.T i).cell then piece M k f h.choose x else 0

theorem interpolant_on_cell (R : FixedRealization Ω) (k : ℕ) (hk : 0 < k)
    (f : E d → ℝ) (i : Fin R.mesh.n) :
    EqOn (interpolant R.mesh k f) (piece R.mesh k f i) (R.mesh.T i).cell := by
  intro x hx
  unfold interpolant
  split_ifs with h
  · exact pieces_agree R k hk f h.choose i h.choose_spec hx
  · exact (h ⟨i,hx⟩).elim

theorem interpolant_node (R : FixedRealization Ω) (k : ℕ) (hk : 0 < k)
    (f : E d → ℝ) (i : Fin R.mesh.n) (a : BaryIndex d k) :
    interpolant R.mesh k f (PolynomialNodal.physicalNode R.mesh i a) =
      f (PolynomialNodal.physicalNode R.mesh i a) := by
  rw [interpolant_on_cell R k hk f i (PolynomialNodal.physicalNode_mem R.mesh i hk a)]
  exact piece_node R.mesh k hk f i a

section Supported
variable (R : FixedRealization Ω) (k : ℕ) (hk : 0 < k)
  (f : E d → ℝ) (K : Set (E d))
  (hstar : ∀ (i : Fin R.mesh.n) (a : BaryIndex d k),
    f (PolynomialNodal.physicalNode R.mesh i a) ≠ 0 → (R.mesh.T i).cell ⊆ K)

include hstar in
theorem piece_zero_outside (i : Fin R.mesh.n) {x : E d}
    (hx : x ∈ (R.mesh.T i).cell) (hxK : x ∉ K) : piece R.mesh k f i x = 0 := by
  have hz (a : BaryIndex d k) : f (PolynomialNodal.physicalNode R.mesh i a) = 0 := by
    by_contra h
    exact hxK (hstar i a h hx)
  have he : (fun a : BaryIndex d k => f (PolynomialNodal.physicalNode R.mesh i a)) = 0 :=
    funext hz
  simp only [piece,Function.comp_apply,referencePiece,he,map_zero,
    Submodule.coe_zero,Pi.zero_apply]

include hstar in
theorem interpolant_zero_outside : EqOn (interpolant R.mesh k f) 0 Kᶜ := by
  intro x hx
  unfold interpolant
  split_ifs with h
  · exact piece_zero_outside R k f K hstar h.choose h.choose_spec hx
  · rfl

include hk hstar in
theorem interpolant_continuous (hKΩ : K ⊆ (Ω : Set (E d))) :
    Continuous (interpolant R.mesh k f) := by
  let U := ⋃ i : Fin R.mesh.n, (R.mesh.T i).cell
  have hfinite := locallyFinite_of_finite (fun i : Fin R.mesh.n => (R.mesh.T i).cell)
  have hU : IsClosed U := hfinite.isClosed_iUnion (fun i => (R.mesh.T i).compactCell.isClosed)
  have hcU : ContinuousOn (interpolant R.mesh k f) U :=
    hfinite.continuousOn_iUnion (fun i => (R.mesh.T i).compactCell.isClosed)
      (fun i => (referencePiece_contDiff R.mesh k f i).continuous.comp_continuousOn
        (R.mesh.T i).inverseCont |>.congr (interpolant_on_cell R k hk f i))
  have hcext : ContinuousOn (interpolant R.mesh k f) (Ω : Set (E d))ᶜ :=
    continuousOn_const.congr ((interpolant_zero_outside R k f K hstar).mono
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

include hk hstar in
theorem interpolant_lipschitz (hKΩ : K ⊆ (Ω : Set (E d))) :
    ∃ C : ℝ≥0, LipschitzWith C (interpolant R.mesh k f) := by
  choose L hL using fun i => piece_lipschitzOn R k f i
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
    · exact (hg i).weaken (Finset.single_le_sum (fun j _ => (zero_le : 0 ≤ L j)) (Finset.mem_univ i))
  have hselection : ∀ x ∈ (univ : Set (E d)),
      ∃ i, interpolant R.mesh k f x = a i x := by
    intro x _
    unfold interpolant
    split_ifs with h
    · exact ⟨some h.choose,hge h.choose h.choose_spec⟩
    · exact ⟨none,rfl⟩
  refine ⟨C,lipschitzOnWith_univ.mp ?_⟩
  exact RitzMain.Geometry.Suspension.finiteScalarSelection_lipschitzOn_convex
    convex_univ (interpolant_continuous R k hk f K hstar hKΩ).continuousOn ha hselection

include hstar in
theorem interpolant_tsupport_subset (hK : IsClosed K) :
    tsupport (interpolant R.mesh k f) ⊆ K := by
  apply closure_minimal _ hK
  intro x hx
  by_contra hxK
  exact hx (interpolant_zero_outside R k f K hstar hxK)

include hk hstar in
/-- The actual full-lattice field, its actual H01 gradient, and full Pk
membership on the original mesh.  No P1-only substitute is used. -/
theorem exists_fullMappedPk_interpolant
    (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (E d))) :
    ∃ u : (R.mesh.pkStage k).V,
      (H01_value Ω u.val : E d → ℝ) =ᵐ[volume] interpolant R.mesh k f ∧
      (H01_gradient Ω u.val : E d → E d) =ᵐ[volume]
        gradient (interpolant R.mesh k f) := by
  obtain ⟨C,hC⟩ := interpolant_lipschitz R k hk f K hstar hKΩ
  have hs := interpolant_tsupport_subset R k f K hstar hK.isClosed
  have hcs : HasCompactSupport (interpolant R.mesh k f) :=
    hK.of_isClosed_subset isClosed_closure hs
  obtain ⟨u,hu,hDu⟩ := exists_H01_of_compactLipschitz hC hcs Ω (hs.trans hKΩ)
  have hP : u ∈ (R.mesh.pkStage k).V := by
    apply (mem_fullMappedP_iff Ω (fun _ : Fin R.mesh.n => k) R.mesh.T u).mpr
    intro i
    obtain ⟨c,hc⟩ := (referencePiece R.mesh k f i).property
    refine ⟨c,(hu.filter_mono (ae_mono Measure.restrict_le_self)).trans ?_⟩
    apply (ae_restrict_iff' (R.mesh.T i).compactCell.measurableSet).mpr
    exact Eventually.of_forall (fun x hx => by
      rw [interpolant_on_cell R k hk f i hx]
      change (referencePiece R.mesh k f i).val ((R.mesh.T i).inverse x) =
        evalPolynomial c ((R.mesh.T i).inverse x)
      exact congrFun hc.symm _)
  exact ⟨⟨u,hP⟩,hu,hDu⟩

end Supported
end RitzPk.Completion.FullMappedNodal
