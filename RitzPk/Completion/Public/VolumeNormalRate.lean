import RitzPk.Completion.Geometry.VolumeNormalFacet
import RitzPk.Completion.Public.PolynomialStageNormals
import RitzPk.Completion.Public.PolynomialModulusEstimate

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzPk.Completion.Geometry Set Metric Filter
open scoped Classical Topology BigOperators

variable {d q g : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : BoundaryPresentation Ω q}

namespace RefinedNormals
open PieceNormal

abbrev Index (T : ReconstructedBoundaryReference P) :=
  Σ a : Fin P.count, Fin (T.boundary.count a)

def face (T : ReconstructedBoundaryReference P) (i : Index T) : Set (E d) :=
  T.realization.mesh.physicalFace (T.boundary.cell i.1 i.2) (T.boundary.face i.1 i.2)

theorem face_parent (T : ReconstructedBoundaryReference P) (i : Index T) :
    face T i ⊆ P.realization.mesh.physicalFace (P.cell i.1) (P.face i.1) := by
  rw [← T.boundary.boundaryCover i.1]
  intro z hz
  exact mem_iUnion.mpr ⟨i.2,hz⟩

theorem face_frontier (T : ReconstructedBoundaryReference P) (i : Index T) :
    face T i ⊆ frontier (Ω : Set (E d)) := by
  rw [← P.cover]
  intro z hz
  exact mem_iUnion.mpr ⟨i.1,face_parent T i hz⟩

theorem cover (T : ReconstructedBoundaryReference P) :
    frontier (Ω : Set (E d)) ⊆ ⋃ i, face T i := by
  intro z hz
  rw [← P.cover] at hz
  obtain ⟨a,ha⟩ := mem_iUnion.mp hz
  rw [← T.boundary.boundaryCover a] at ha
  obtain ⟨b,hb⟩ := mem_iUnion.mp ha
  exact mem_iUnion.mpr ⟨⟨a,b⟩,hb⟩

theorem face_closed (T : ReconstructedBoundaryReference P) (i : Index T) :
    IsClosed (face T i) := by
  let j := T.boundary.cell i.1 i.2
  let s := T.boundary.face i.1 i.2
  have hc : IsCompact (T.realization.mesh.referenceFace j s) :=
    (s.finite_toSet.image (T.realization.mesh.vertices j)).isCompact_convexHull ℝ
  exact (hc.image_of_continuousOn ((T.realization.mesh.T j).forwardCont.mono
    (FixedChart.referenceFace_subset T.realization.mesh j s))).isClosed

abbrev err (T : ReconstructedBoundaryReference P) (D : ℝ) :=
  polynomialInterpolationError q (dilated T.realization q D)

theorem err_nonneg (T : ReconstructedBoundaryReference P) (D : ℝ)
    {h : ℝ} (hh : 0 ≤ h) : 0 ≤ err T D h :=
  mul_nonneg (pow_nonneg hh (q-1)) (fullVolumeModulus_nonnegative T.realization q _)

theorem err_limit (T : ReconstructedBoundaryReference P)
    (reg : ∀ i, RegularCellExtension (T.realization.mesh.T i) q) (D : ℝ) :
    Tendsto (err T D) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  (VolumeOscillation.error_tends_zero T.realization reg D).mono_left nhdsWithin_le_nhds

theorem radius_limit (T : ReconstructedBoundaryReference P)
    (reg : ∀ i, RegularCellExtension (T.realization.mesh.T i) q) (D A : ℝ) :
    Tendsto (fun h => A*h*err T D h) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [mul_zero] using (ht.const_mul A).mul (err_limit T reg D)

/-- First order uses the volume derivatives of the two points of the
same reconstructed facet. The original closed-piece normal is used
only to avoid flipping orientation. -/
theorem first_order {P₁ : BoundaryPresentation Ω 1}
    (hd : 1 ≤ d) (J : P₁.MixedJoins g) (T : ReconstructedBoundaryReference P₁)
    (reg : ∀ i, RegularCellExtension (T.realization.mesh.T i) 1)
    {D : ℝ} (hD : 1 ≤ D) (A : ℝ) (i : Index T) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ x ∈ face T i, x ∉ J.selected → ∀ y ∈ face T i, y ∉ J.selected →
        dist x y ≤ A*h*err T D h → dist (J.normal x) (J.normal y) ≤ K*err T D h := by
  let R := T.realization
  let j := T.boundary.cell i.1 i.2
  let s := T.boundary.face i.1 i.2
  let F := (R.mesh.T j).forward
  let L := R.chartBound j
  have hL : 0 < L := (R.chartBiLipschitz j).1
  obtain ⟨K,hK,hbound⟩ := VolumeNormal.inverse_bound R j (reg j)
  obtain ⟨r,hr,hacute⟩ := closedPieceNormal_acute_radius hd P₁ i.1
  have hlim : Tendsto (fun h => L*A*err T D h) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (err_limit T reg D).const_mul (L*A)
  refine ⟨2*K,mul_pos (by norm_num) hK,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (radius_limit T reg D A).eventually (gt_mem_nhds hr),
    hlim.eventually (gt_mem_nhds (zero_lt_one.trans_le hD))] with h hh hrad hsmall
  intro x hx hxs y hy hys hdist
  have hxP := face_parent T i hx
  have hyP := face_parent T i hy
  have hn := J.normalValid x ⟨face_frontier T i hx,hxs⟩
  have hm := J.normalValid y ⟨face_frontier T i hy,hys⟩
  have ha : 0 ≤ inner ℝ (J.normal x) (J.normal y) := by
    rw [← closedPieceNormal_agrees P₁ J i.1 hxP hxs,
      ← closedPieceNormal_agrees P₁ J i.1 hyP hys]
    exact hacute x hxP y hyP (hdist.trans_lt hrad)
  change x ∈ F '' R.mesh.referenceFace j s at hx
  change y ∈ F '' R.mesh.referenceFace j s at hy
  obtain ⟨ξ,hξ,rfl⟩ := hx
  obtain ⟨η,hη,rfl⟩ := hy
  have hξ' := FixedChart.referenceFace_subset R.mesh j s hξ
  have hη' := FixedChart.referenceFace_subset R.mesh j s hη
  have hξη : dist ξ η ≤ D*h := by
    have hs : L*A*err T D h < D := hsmall
    have hinv := (div_le_iff₀ hL).mp ((R.chartBiLipschitz j).2 ξ hξ' η hη').1
    calc
      dist ξ η ≤ dist (F ξ) (F η)*L := hinv
      _ ≤ (A*h*err T D h)*L := mul_le_mul_of_nonneg_right hdist hL.le
      _ = (L*A*err T D h)*h := by ring
      _ ≤ D*h := mul_le_mul_of_nonneg_right hs.le (le_of_lt hh)
  have hderiv : ‖fderiv ℝ F ξ - fderiv ℝ F η‖ ≤ err T D h := by
    have he : ‖fderiv ℝ F ξ - fderiv ℝ F η‖ =
        ‖iteratedFDeriv ℝ 1 F ξ - iteratedFDeriv ℝ 1 F η‖ := by
      simpa only [iteratedFDerivWithin_univ,fderivWithin_univ,dist_eq_norm] using
        (dist_iteratedFDerivWithin_one (𝕜 := ℝ) (s := Set.univ) (t := Set.univ)
          (x := ξ) (y := η) F F uniqueDiffWithinAt_univ uniqueDiffWithinAt_univ).symm
    rw [he]
    simpa only [err,polynomialInterpolationError,dilated,Nat.sub_self,pow_zero,one_mul]
      using VolumeOscillation.pair R reg j hξ' hη' hξη
  apply (VolumeNormal.compare R j (reg j) s (T.boundary.facet i.1 i.2)
    (face_frontier T i) hξ hη hn hm ha).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hbound ξ hξ') (by norm_num))
    hderiv (norm_nonneg _) (mul_pos (by norm_num) hK).le

theorem on_face (hd : 1 ≤ d) (hq : 1 ≤ q) (J : P.MixedJoins g)
    (T : ReconstructedBoundaryReference P)
    (reg : ∀ i, RegularCellExtension (T.realization.mesh.T i) q)
    {D : ℝ} (hD : 1 ≤ D) (A : ℝ) (i : Index T) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ x ∈ face T i, x ∉ J.selected → ∀ y ∈ face T i, y ∉ J.selected →
        dist x y ≤ A*h*err T D h → dist (J.normal x) (J.normal y) ≤ K*err T D h := by
  by_cases hq1 : q = 1
  · subst q
    exact first_order hd J T reg hD A i
  obtain ⟨K,hK,hLip⟩ := exists_higher_order_normal_lipschitz hd (by omega) P
  have hlim : Tendsto (fun h : ℝ => A*h) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using!
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (a:=0))).const_mul A
  refine ⟨K,hK,?_⟩
  filter_upwards [self_mem_nhdsWithin,hlim.eventually (gt_mem_nhds zero_lt_one)]
    with h hh hsmall
  intro x hx hxs y hy hys hdist
  have hxP := face_parent T i hx
  have hyP := face_parent T i hy
  rw [← closedPieceNormal_agrees P J i.1 hxP hxs,← closedPieceNormal_agrees P J i.1 hyP hys]
  apply (hLip i.1 x hxP y hyP).trans
  apply mul_le_mul_of_nonneg_left _ hK.le
  apply hdist.trans
  have hs : A*h < 1 := hsmall
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hs.le
    (err_nonneg T D (le_of_lt hh))

/-- Paste over the fixed *reconstructed* facets. Only the connecting
set must avoid the selected seams. Its intersections with a facet may
be disconnected and the connecting set can revisit a facet. -/
theorem paste (hd : 1 ≤ d) (hq : 1 ≤ q) (J : P.MixedJoins g)
    (T : ReconstructedBoundaryReference P)
    (reg : ∀ i, RegularCellExtension (T.realization.mesh.T i) q)
    {D : ℝ} (hD : 1 ≤ D) (A : ℝ) :
    ∃ L K : ℝ, 1 ≤ L ∧ 0 < K ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ x ∈ frontier (Ω : Set (E d)) \ J.selected, ∀ p ∈ frontier (Ω : Set (E d)),
        dist x p ≤ A*h*err T D h → (∀ z ∈ J.selected, L*dist x p < dist x z) →
          dist (J.normal x) (J.normal p) ≤ K*err T D h := by
  have hcompact : IsCompact (frontier (Ω : Set (E d))) :=
    P.realization.mesh.bounded.isCompact_closure.of_isClosed_subset
      isClosed_frontier frontier_subset_closure
  obtain ⟨L,r,hL,hr,hsets⟩ := exists_small_connected_boundary_set P.oneSided hcompact
  have hL0 := zero_lt_one.trans_le hL
  choose K hK hpiece using on_face hd hq J T reg hD (2*L*A)
  let B := 1+∑ i : Index T, K i
  have hsum : 0 ≤ ∑ i : Index T, K i := Finset.sum_nonneg (fun i _ => (hK i).le)
  have hB : 0 < B := by dsimp only [B]; linarith
  have hle (i : Index T) : K i ≤ B :=
    (Finset.single_le_sum (fun j _ => (hK j).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨L,(2*(Fintype.card (Index T) : ℝ)+2)*B,hL,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,Filter.eventually_all.mpr hpiece,
    (radius_limit T reg D A).eventually (gt_mem_nhds hr)] with h hh hlocal hradius
  intro x hx p hp hdist hsep
  obtain ⟨S,_,hS,hxS,hpS,hfront,hball⟩ :=
    hsets x hx.1 p hp (hdist.trans_lt hradius)
  have havoid (z : E d) (hz : z ∈ S) : z ∉ J.selected :=
    fun hzJ => (not_lt_of_ge (hball z hz)) (hsep z hzJ)
  have hE := err_nonneg T D (le_of_lt hh)
  rw [mul_assoc]
  refine finite_closed_cover_oscillation S (face T) J.normal hS (face_closed T)
    (hfront.trans (cover T)) (mul_nonneg hB.le hE) ?_ x hxS p hpS
  intro i u hu v hv
  apply le_trans _ (mul_le_mul_of_nonneg_right (hle i) hE)
  apply hlocal i u hu.2 (havoid u hu.1) v hv.2 (havoid v hv.1)
  calc
    dist u v ≤ dist u x + dist x v := dist_triangle _ _ _
    _ ≤ L*dist x p + L*dist x p :=
      add_le_add (by rw [dist_comm u x]; exact hball u hu.1) (hball v hv.1)
    _ = (2*L)*dist x p := by ring
    _ ≤ (2*L)*(A*h*err T D h) :=
      mul_le_mul_of_nonneg_left hdist (mul_pos (by norm_num) hL0).le
    _ = (2*L*A)*h*err T D h := by ring

end RefinedNormals

/-- A single constant for the matched and every-nearest estimates.
The exceptional set is the target skeleton produced by Stage.matched.
The normal comparison is uniform in the actual target realization. -/
theorem volume_normal_rate (hd : 2 ≤ d) (hq : 1 ≤ q) (J : P.MixedJoins g)
    (T : ReconstructedBoundaryReference P)
    (reg : ∀ i, RegularCellExtension (T.realization.mesh.T i) q)
    {D C : ℝ} (hD : 1 ≤ D) (hC : 0 < C) :
    ∃ N : ℝ, 0 < N ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ {U : FixedRealization Ω} (Y : Stage U g),
      (∀ z ∈ J.selected, Y.home z = z) →
      (∀ x, dist (Y.home x) x ≤ C*h*polynomialInterpolationError q (dilated T.realization q D) h) →
      (∀ x y, dist (Y.home x-x) (Y.home y-y) ≤
         C*polynomialInterpolationError q (dilated T.realization q D) h*dist x y) →
      NormalControl J Y (N*polynomialInterpolationError q (dilated T.realization q D) h) := by
  obtain ⟨L,K,hL,hK,hpaste⟩ := RefinedNormals.paste (by omega) hq J T reg hD (2*C)
  let e := RefinedNormals.err T D
  have hlim : Tendsto (fun h => 2*L*(C*e h)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using ((RefinedNormals.err_limit T reg D).const_mul C).const_mul (2*L)
  refine ⟨2*C+K,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,hpaste,hlim.eventually (gt_mem_nhds zero_lt_one)]
    with h hh hpatch hsmall
  intro U Y hfix hv hs
  have he : 0 ≤ e h := RefinedNormals.err_nonneg T D (le_of_lt hh)
  have hb := mul_nonneg hC.le he
  obtain ⟨S,hS,hmatch⟩ := Y.matched hd J hb hs
  refine ⟨S,hS,?_⟩
  intro x hx hxS
  obtain ⟨n,hn,hnx⟩ := hmatch x hx hxS
  have hm : dist n (J.normal x) ≤ 2*C*e h := by rw [mul_assoc]; exact hnx
  refine ⟨n,hn,hm.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK.le) he),?_⟩
  intro p hp hnear
  obtain ⟨hsep,hpS⟩ := nearest_seam_clearance_any_degree (P := P) Y.home J hL hb hsmall
    hfix (fun a _ b _ => hs a b) hx hnear
  have hdist : dist x p ≤ 2*C*h*e h := by
    calc
      _ ≤ 2*dist (Y.home x) x := nearest_distance_le_twice hx.1 hnear
      _ ≤ 2*(C*h*e h) := mul_le_mul_of_nonneg_left (hv x) (by norm_num)
      _ = _ := by ring
  refine ⟨J.normalValid p ⟨hp,hpS⟩,?_⟩
  calc
    dist n (J.normal p) ≤ dist n (J.normal x) + dist (J.normal x) (J.normal p) :=
      dist_triangle _ _ _
    _ ≤ 2*C*e h + K*e h := add_le_add hm (hpatch x hx p hp hdist hsep)
    _ = (2*C+K)*e h := by ring

end RitzPk.Completion.Public.PolynomialHistory.NodalImage
