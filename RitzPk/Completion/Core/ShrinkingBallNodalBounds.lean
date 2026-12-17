import RitzPk.Completion.Core.ShrinkingBallFlattening
import RitzPk.Completion.Core.CompatibleNodalError
import RitzPk.Completion.Core.H01RepresentativeError
import Mathlib.Topology.Instances.ENNReal.Lemmas

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.ShrinkingBalls
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set Metric MeasureTheory Filter
open CompatibleNodal Geometry.ShrinkingBalls
open scoped Classical BigOperators NNReal ENNReal Distributions Topology

variable {d N : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def influenceRegion (s : Finset (Fin N)) (c : Fin N → E d) (A H : ℝ) : Set (E d) :=
  ⋃ a ∈ s, closedBall (c a) (2*A+H)

theorem influenceRegion_measurable (s : Finset (Fin N)) (c : Fin N → E d) (A H : ℝ) :
    MeasurableSet (influenceRegion s c A H) :=
  MeasurableSet.iUnion (fun _ => MeasurableSet.iUnion (fun _ => isClosed_closedBall.measurableSet))

theorem inner_ball_subset_influenceRegion (s : Finset (Fin N)) (c : Fin N → E d)
    (r : Fin N → ℝ) {A H : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hrA : ∀ a ∈ s, r a ≤ A) {a : Fin N} (ha : a ∈ s) :
    closedBall (c a) (r a) ⊆ influenceRegion s c A H := by
  intro x hx
  refine mem_iUnion₂.mpr ⟨a,ha,?_⟩
  change dist x (c a) ≤ _
  have hx' : dist x (c a) ≤ r a := hx
  have h := hrA a ha
  linarith

/-- At a point outside the enlarged region, all points of its actual
cell, including all physical vertices, have unchanged scalar data. -/
theorem flatten_eqOn_cell_of_not_influence (M : MappedMesh Ω) (i : Fin M.n)
    (s : Finset (Fin N)) (c : Fin N → E d) (r : Fin N → ℝ)
    (hr : ∀ a ∈ s, 0 < r a) {A H : ℝ} (hrA : ∀ a ∈ s, r a ≤ A)
    (hdiam : diam (M.T i).cell ≤ H) (f : E d → ℝ) {x : E d}
    (hx : x ∈ (M.T i).cell) (hxout : x ∉ influenceRegion s c A H) :
    EqOn (flatten s c r f) f (M.T i).cell := by
  intro y hy
  apply flatten_eq_of_far s c r hr f
  intro a ha
  have hxnot : ¬ dist x (c a) ≤ 2*A+H := fun h =>
    hxout (mem_iUnion₂.mpr ⟨a,ha,h⟩)
  have hxy : dist x y ≤ H :=
    (dist_le_diam_of_mem (M.T i).compactCell.isBounded hx hy).trans hdiam
  have ht := dist_triangle x y (c a)
  have hb := hrA a ha
  linarith

theorem interpolants_eqOn_cell (R : FixedRealization Ω) (f g : E d → ℝ)
    (i : Fin R.mesh.n) (hfg : EqOn f g (R.mesh.T i).cell) :
    EqOn (CompatibleNodal.interpolant R.mesh f) (CompatibleNodal.interpolant R.mesh g)
      (R.mesh.T i).cell := by
  have he : f ∘ physicalVertex R.mesh i=g ∘ physicalVertex R.mesh i :=
    funext (fun a => hfg (physicalVertex_mem R.mesh i a))
  intro x hx
  rw [interpolant_on_cell R f i hx,interpolant_on_cell R g i hx]
  simp only [CompatibleNodal.piece,referencePiece,he]

theorem interpolant_eqOn_constant_cell (R : FixedRealization Ω) (g : E d → ℝ)
    (i : Fin R.mesh.n) (z : ℝ) (hz : EqOn g (fun _ => z) (R.mesh.T i).cell) :
    EqOn (CompatibleNodal.interpolant R.mesh g) (fun _ => z) (R.mesh.T i).cell := by
  have he : referencePiece R.mesh g i=AffineMap.const ℝ (E d) z := by
    exact (nodal_unique (referenceBasis R.mesh i) (g ∘ physicalVertex R.mesh i)
      (AffineMap.const ℝ (E d) z)
      (fun a => (hz (physicalVertex_mem R.mesh i a)).symm)).symm
  intro x hx
  rw [interpolant_on_cell R g i hx]
  simp only [CompatibleNodal.piece,Function.comp_apply,he,AffineMap.const_apply]

theorem ae_interpolant_gradient_zero (R : FixedRealization Ω) (g : E d → ℝ)
    (i : Fin R.mesh.n) (z : ℝ) (hz : EqOn g (fun _ => z) (R.mesh.T i).cell) :
    ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell,
      gradient (CompatibleNodal.interpolant R.mesh g) x=0 := by
  filter_upwards [ae_cell_interior R i] with x hx
  have hloc : CompatibleNodal.interpolant R.mesh g =ᶠ[𝓝 x] (fun _ => z) :=
    Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hx)
      (fun y hy => interpolant_eqOn_constant_cell R g i z hz hy)
  rw [gradient, hloc.fderiv_eq, (hasFDerivAt_const z x).fderiv, map_zero]

/-- A Lipschitz input, without differentiability, controls the actual
physical affine nodal derivative by the physical shape ratio. -/
theorem affine_piece_derivative_le (M : MappedMesh Ω) (i : Fin M.n)
    (ha : M.WholeMapAffine i) {Γ L : ℝ≥0} (hshape : M.ShapeBound Γ)
    {f : E d → ℝ} (hf : LipschitzWith L f) (x : E d) :
    ‖fderiv ℝ (Public.IntrinsicNodal.piece M f i) x‖ ≤
      ((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(L : ℝ) := by
  let b := Public.AvailableHost.physicalBasis M i ha
  let a₀ : Fin (d+1) := ⟨0,Nat.zero_lt_succ d⟩
  have hb : convexHull ℝ (range b)=(M.T i).cell :=
    Public.AvailableHost.physicalBasis_hull M i ha
  have hv : b a₀ ∈ (M.T i).cell := by
    rw [← hb]
    exact subset_convexHull ℝ _ (mem_range_self a₀)
  have hcoord : (∑ a, ‖coordDerivative b a‖)*diam (M.T i).cell ≤
      ((d+1 : ℕ) : ℝ)*(Γ : ℝ) := by
    have hs := hshape i
    have h := sum_coordDerivative_mul_diam_le_of_shape b (Γ := (Γ : ℝ))
      (by rw [hb]; exact hs.1) (by rw [hb]; exact hs.2)
    simpa only [hb,Fintype.card_fin] using h
  have he : nodalDerivative b (f ∘ b)=
      nodalDerivative b (fun a => f (b a)-f (b a₀)) := by
    simpa only [sub_zero,ContinuousLinearMap.zero_apply] using
      nodalDerivative_sub_firstOrder b f (b a₀) 0
  rw [Public.IntrinsicNodal.piece_of_affine M f i ha,nodal_fderiv]
  change ‖nodalDerivative b (f ∘ b)‖ ≤ _
  rw [he]
  calc
    _ ≤ ∑ a, ‖coordDerivative b a‖*‖f (b a)-f (b a₀)‖ := nodalDerivative_norm_le _ _
    _ ≤ ∑ a, ‖coordDerivative b a‖*((L : ℝ)*diam (M.T i).cell) := by
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [← dist_eq_norm]
      exact (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
        (by simpa only [dist_eq_norm] using Public.IntrinsicNodal.vertex_distance M i ha hv a)
        L.coe_nonneg)
    _ = ((∑ a, ‖coordDerivative b a‖)*diam (M.T i).cell)*(L : ℝ) := by
      rw [← Finset.sum_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoord L.coe_nonneg

theorem ae_affine_gradient_norm (R : FixedRealization Ω) (i : Fin R.mesh.n)
    (ha : R.mesh.WholeMapAffine i) {Γ L : ℝ≥0} (hshape : R.mesh.ShapeBound Γ)
    {f : E d → ℝ} (hf : LipschitzWith L f) :
    ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell,
      ‖gradient (CompatibleNodal.interpolant R.mesh f) x‖ ≤
        ((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(L : ℝ) := by
  filter_upwards [ae_cell_interior R i] with x hx
  have hloc : CompatibleNodal.interpolant R.mesh f =ᶠ[𝓝 x]
      Public.IntrinsicNodal.piece R.mesh f i :=
    Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hx) (fun y hy =>
      (interpolant_on_cell R f i hy).trans (piece_eq_physical R.mesh f i ha hy))
  simpa only [gradient,LinearIsometryEquiv.norm_map,hloc.fderiv_eq] using
    affine_piece_derivative_le R.mesh i ha hshape hf x

theorem flattened_active_cell_subset (M : MappedMesh Ω)
    (s : Finset (Fin N)) (c : Fin N → E d) (r : Fin N → ℝ)
    (hr : ∀ a ∈ s, 0 < r a) {A H δ : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ a ∈ s, r a ≤ A) (hδ : H+2*A ≤ δ)
    (hdiam : ∀ i, diam (M.T i).cell ≤ H) (f : E d → ℝ)
    (i : Fin M.n) (a : Fin (d+1))
    (ha : flatten s c r f (physicalVertex M i a)≠0) :
    (M.T i).cell ⊆ cthickening δ (tsupport f) := by
  intro x hx
  apply flatten_nonzero_near_support s c r hr hA0 hA hδ f ha
  exact (dist_le_diam_of_mem (M.T i).compactCell.isBounded hx
    (physicalVertex_mem M i a)).trans (hdiam i)

/-- Value comparison is with the original smooth input, not with a
fictitious smooth version of the flattened Lipschitz function. -/
theorem mixed_value_error_le (R : FixedRealization Ω) (f g : E d → ℝ)
    {L : ℝ≥0} (hg : LipschitzWith L g) {V H : ℝ} (hV : 0 ≤ V) (hH : 0 ≤ H)
    (hvalue : ∀ x, ‖g x-f x‖ ≤ V) (hdiam : ∀ i, diam (R.mesh.T i).cell ≤ H)
    (K : Set (E d)) (hKΩ : K ⊆ (Ω : Set (E d))) (hfK : tsupport f ⊆ K)
    (hstar : ∀ (i : Fin R.mesh.n) (a : Fin (d+1)),
      g (physicalVertex R.mesh i a)≠0 → (R.mesh.T i).cell ⊆ K) :
    ∀ x, ENNReal.ofReal (‖CompatibleNodal.interpolant R.mesh g x-f x‖^2) ≤
      K.indicator (fun _ => ENNReal.ofReal (((L : ℝ)*H+V)^2)) x := by
  intro x
  by_cases hxK : x ∈ K
  · rw [Set.indicator_of_mem hxK]
    have hxClosure := subset_closure (hKΩ hxK)
    rw [R.mesh.cover] at hxClosure
    obtain ⟨i,hi⟩ := mem_iUnion.mp hxClosure
    have hval : ‖CompatibleNodal.interpolant R.mesh g x-f x‖ ≤ (L : ℝ)*H+V := by
      calc
        _ = ‖(CompatibleNodal.interpolant R.mesh g x-g x)+(g x-f x)‖ := by congr 1; ring
        _ ≤ ‖CompatibleNodal.interpolant R.mesh g x-g x‖+‖g x-f x‖ := norm_add_le _ _
        _ ≤ (L : ℝ)*H+V := add_le_add (by
          rw [interpolant_on_cell R g i hi]
          exact (piece_value_error R.mesh i hg hi).trans
            (mul_le_mul_of_nonneg_left (hdiam i) L.coe_nonneg)) (hvalue x)
    exact ENNReal.ofReal_le_ofReal
      ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hval)
  · have hI := interpolant_zero_outside R g K hstar hxK
    have hf₀ := image_eq_zero_of_notMem_tsupport (fun h => hxK (hfK h))
    simp only [hI,Pi.zero_apply,hf₀,sub_self,norm_zero,zero_pow (by decide : 2≠0),
      ENNReal.ofReal_zero,Set.indicator_of_notMem hxK,le_refl]

/-- The full actual gradient estimate after flattening. The input
`hbad` is only a whole-cell geometric containment in the explicitly
merged inner balls; the zero gradient is derived here from it. -/
theorem flattened_gradient_error_le (R : FixedRealization Ω)
    (s : Finset (Fin N)) (c : Fin N → E d) (r : Fin N → ℝ)
    (hr : ∀ a ∈ s, 0 < r a) (hsep : DoubledSeparated s c r)
    {A H : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H) (hrA : ∀ a ∈ s, r a ≤ A)
    {f : E d → ℝ} {B C Γ L : ℝ≥0} (hf : LipschitzWith B f)
    (hfD : Differentiable ℝ f) (hC : LipschitzWith C (fderiv ℝ f))
    (hshape : R.mesh.ShapeBound Γ) (hg : LipschitzWith L (flatten s c r f))
    (hdiam : ∀ i, diam (R.mesh.T i).cell ≤ H)
    (K : Set (E d)) (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (E d)))
    (hfK : tsupport f ⊆ K)
    (hstar : ∀ (i : Fin R.mesh.n) (a : Fin (d+1)),
      flatten s c r f (physicalVertex R.mesh i a)≠0 → (R.mesh.T i).cell ⊆ K)
    (hbad : ∀ i, ¬ R.mesh.WholeMapAffine i → ((R.mesh.T i).cell∩K).Nonempty →
      ∃ a ∈ s, (R.mesh.T i).cell ⊆ closedBall (c a) (r a)) :
    ∀ᵐ x ∂volume,
      ENNReal.ofReal (‖gradient (CompatibleNodal.interpolant R.mesh (flatten s c r f)) x-
        gradient f x‖^2) ≤
      K.indicator (fun _ => ENNReal.ofReal
        ((((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(C : ℝ)*H)^2)) x+
      (influenceRegion s c A H).indicator (fun _ => ENNReal.ofReal
        ((((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(L : ℝ)+(B : ℝ))^2)) x := by
  let g := flatten s c r f
  have hgood : ∀ i : Fin R.mesh.n, ∀ᵐ x ∂volume,
      x∈(R.mesh.T i).cell → R.mesh.WholeMapAffine i →
        ‖gradient (CompatibleNodal.interpolant R.mesh g) x‖ ≤
          ((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(L : ℝ) := by
    intro i
    by_cases ha : R.mesh.WholeMapAffine i
    · exact ((ae_restrict_iff' (R.mesh.T i).compactCell.measurableSet).mp
        (ae_affine_gradient_norm R i ha hshape hg)).mono (fun _ hx hcell _ => hx hcell)
    · exact Eventually.of_forall (fun _ _ h => (ha h).elim)
  have htaylor : ∀ i : Fin R.mesh.n, ∀ᵐ x ∂volume,
      x∈(R.mesh.T i).cell → R.mesh.WholeMapAffine i →
        ‖gradient (CompatibleNodal.interpolant R.mesh f) x-gradient f x‖ ≤
          ((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(C : ℝ)*H := by
    intro i
    by_cases ha : R.mesh.WholeMapAffine i
    · exact ((ae_restrict_iff' (R.mesh.T i).compactCell.measurableSet).mp
        (ae_interpolant_gradient_error_affine R i ha hshape hfD hC (hdiam i))).mono (fun _ hx hcell _ => hx hcell)
    · exact Eventually.of_forall (fun _ _ h => (ha h).elim)
  have hzero : ∀ i : Fin R.mesh.n, ∀ᵐ x ∂volume,
      x∈(R.mesh.T i).cell → x∈K → ¬ R.mesh.WholeMapAffine i →
        gradient (CompatibleNodal.interpolant R.mesh g) x=0 := by
    intro i
    by_cases ha : R.mesh.WholeMapAffine i
    · exact Eventually.of_forall (fun _ _ _ h => (h ha).elim)
    · by_cases hmeet : ((R.mesh.T i).cell∩K).Nonempty
      · obtain ⟨a,has,hcell⟩ := hbad i ha hmeet
        have hc : EqOn g (fun _ => f (c a)) (R.mesh.T i).cell :=
          (flatten_on_inner_ball s c r hr hsep f has).mono hcell
        exact ((ae_restrict_iff' (R.mesh.T i).compactCell.measurableSet).mp
          (ae_interpolant_gradient_zero R g i (f (c a)) hc)).mono (fun _ hx hcell _ _ => hx hcell)
      · exact Eventually.of_forall (fun x hx hxK _ => (hmeet ⟨x,hx,hxK⟩).elim)
  have hinterior : ∀ i : Fin R.mesh.n, ∀ᵐ x ∂volume,
      x∈(R.mesh.T i).cell → x∈interior (R.mesh.T i).cell := fun i =>
    (ae_restrict_iff' (R.mesh.T i).compactCell.measurableSet).mp (ae_cell_interior R i)
  have hfgrad (x : E d) : ‖gradient f x‖ ≤ (B : ℝ) := by
    simpa only [gradient,LinearIsometryEquiv.norm_map] using norm_fderiv_le_of_lipschitz ℝ hf
  filter_upwards [ae_all_iff.mpr hgood,ae_all_iff.mpr htaylor,
    ae_all_iff.mpr hzero,ae_all_iff.mpr hinterior] with x hxgood hxtaylor hxzero hxint
  by_cases hxK : x∈K
  · have hxClosure := subset_closure (hKΩ hxK)
    rw [R.mesh.cover] at hxClosure
    obtain ⟨i,hi⟩ := mem_iUnion.mp hxClosure
    by_cases ha : R.mesh.WholeMapAffine i
    · by_cases hxU : x∈influenceRegion s c A H
      · have hnorm : ‖gradient (CompatibleNodal.interpolant R.mesh g) x-gradient f x‖ ≤
            ((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(L : ℝ)+(B : ℝ) :=
          (norm_sub_le _ _).trans (add_le_add (hxgood i hi ha) (hfgrad x))
        rw [Set.indicator_of_mem hxU]
        exact (ENNReal.ofReal_le_ofReal
          ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm)).trans
            (le_add_of_nonneg_left bot_le)
      · have he := flatten_eqOn_cell_of_not_influence R.mesh i s c r hr hrA
          (hdiam i) f hi hxU
        have hloc : CompatibleNodal.interpolant R.mesh g =ᶠ[𝓝 x]
            CompatibleNodal.interpolant R.mesh f :=
          Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp (hxint i hi))
            (fun y hy => interpolants_eqOn_cell R g f i he hy)
        have hgrad : gradient (CompatibleNodal.interpolant R.mesh g) x=
            gradient (CompatibleNodal.interpolant R.mesh f) x := by
          simp only [gradient,hloc.fderiv_eq]
        have hnorm := hxtaylor i hi ha
        rw [Set.indicator_of_mem hxK]
        apply (show ENNReal.ofReal (‖gradient (CompatibleNodal.interpolant R.mesh g) x-
          gradient f x‖^2) ≤ ENNReal.ofReal
            ((((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(C : ℝ)*H)^2) from ?_).trans
              (le_add_of_nonneg_right bot_le)
        rw [hgrad]
        exact ENNReal.ofReal_le_ofReal
          ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm)
    · obtain ⟨a,has,hcell⟩ := hbad i ha ⟨x,hi,hxK⟩
      have hxU := inner_ball_subset_influenceRegion s c r hA hH hrA has (hcell hi)
      have hnorm : ‖gradient (CompatibleNodal.interpolant R.mesh g) x-gradient f x‖ ≤
          ((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(L : ℝ)+(B : ℝ) := by
        rw [hxzero i hi hxK ha,zero_sub,norm_neg]
        exact (hfgrad x).trans (le_add_of_nonneg_left (by positivity))
      rw [Set.indicator_of_mem hxU]
      exact (ENNReal.ofReal_le_ofReal
        ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm)).trans
          (le_add_of_nonneg_left bot_le)
  · have hs := interpolant_tsupport_subset R g K hstar hK.isClosed
    have hI₀ : gradient (CompatibleNodal.interpolant R.mesh g) x=0 := by
      simp only [gradient,fderiv_of_notMem_tsupport ℝ (fun h => hxK (hs h)),map_zero]
    have hf₀ : gradient f x=0 := by
      simp only [gradient,fderiv_of_notMem_tsupport ℝ (fun h => hxK (hfK h)),map_zero]
    rw [hI₀, hf₀, sub_self, norm_zero, zero_pow (by decide : 2≠0), ENNReal.ofReal_zero]
    exact bot_le

end RitzPk.Completion.ShrinkingBalls
