import RitzPk.Completion.Geometry.HostLowShellCompactFamily
import RitzPk.Completion.Geometry.HostAffineCompactTransport
import RitzPk.Completion.Geometry.HostAffineMesh

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar Set Metric
open scoped Classical NNReal Pointwise

variable {d : ℕ}
local instance (priority := high) decEqShellAffineBounds : DecidableEq (E d) := fun a b => Classical.propDecidable (a=b)

def lowShellReturnMap (p : E d) (A : E d ≃L[ℝ] E d) : E d ≃ᵃ[ℝ] E d :=
  lowAffineInsertion p A 1 zero_lt_one

@[simp] theorem lowShellReturnMap_apply (p x : E d) (A : E d ≃L[ℝ] E d) :
    lowShellReturnMap p A x=p+A.symm x := by
  simp only [lowShellReturnMap,lowAffineInsertion_apply,one_smul]

@[simp] theorem lowShellReturnMap_symm_apply (p x : E d) (A : E d ≃L[ℝ] E d) :
    (lowShellReturnMap p A).symm x=A (x-p) := by
  simp only [lowShellReturnMap,lowAffineInsertion_symm_apply,inv_one,one_smul]

theorem lowShellReturnMap_lipschitz (p : E d) (A : E d ≃L[ℝ] E d)
    {L : ℝ} (hL : 0<L) (hA : ‖A.toContinuousLinearMap‖≤L)
    (hAi : ‖A.symm.toContinuousLinearMap‖≤L) :
    LipschitzWith ⟨L,hL.le⟩ (lowShellReturnMap p A) ∧
      LipschitzWith ⟨L,hL.le⟩ (lowShellReturnMap p A).symm := by
  constructor
  · apply (lowAffineInsertion_lipschitz p A 1 zero_lt_one).weaken
    change ‖(1 : ℝ)‖*‖A.symm.toContinuousLinearMap‖≤L
    simpa only [norm_one,one_mul] using hAi
  · apply (lowAffineInsertion_symm_lipschitz p A 1 zero_lt_one).weaken
    change ‖(1 : ℝ)⁻¹‖*‖A.toContinuousLinearMap‖≤L
    simpa only [inv_one,norm_one,one_mul] using hA

def lowShellHostTuple (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (p : E d) (A : E d ≃L[ℝ] E d) : Fin (d+1) → E d :=
  (lowShellReturnMap p A).symm ∘ b

theorem lowShellHostTuple_hull (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (p : E d) (A : E d ≃L[ℝ] E d) :
    convexHull ℝ (range (lowShellHostTuple b p A))=
      (lowShellReturnMap p A).symm '' affineBasisHull b := by
  erw [affineBasisHull,(lowShellReturnMap p A).symm.toAffineMap.image_convexHull,
    ← Set.range_comp]
  rfl

/-- Actual clearance and actual derivative bounds imply membership in
the compact fixed-ball family. The marked point need not be a centroid. -/
theorem lowShellHostTuple_mem (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (p : E d) (A : E d ≃L[ℝ] E d) {L r : ℝ}
    (hL : 0<L) (hr : 0<r) (hA : ‖A.toContinuousLinearMap‖≤L)
    (hAi : ‖A.symm.toContinuousLinearMap‖≤L)
    (hclear : closedBall p r⊆affineBasisHull b) :
    lowShellHostTuple b p A∈lowShellBallHostFamily d
      (L*diam (affineBasisHull b)) (r/L) := by
  have hp := hclear (mem_closedBall_self hr.le)
  refine ⟨?_,?_⟩
  · apply (pi_norm_le_iff_of_nonneg (mul_nonneg hL.le diam_nonneg)).mpr
    intro i
    change ‖(lowShellReturnMap p A).symm (b i)‖≤L*diam (affineBasisHull b)
    rw [lowShellReturnMap_symm_apply]
    have hdist : ‖b i-p‖≤diam (affineBasisHull b) := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem (affineBasisHull_isCompact b).isBounded
        (subset_convexHull ℝ _ (mem_range_self i)) hp
    exact (A.toContinuousLinearMap.le_opNorm (b i-p)).trans
      ((mul_le_mul_of_nonneg_right hA (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hdist hL.le))
  · rw [lowShellHostTuple_hull]
    intro y hy
    refine ⟨lowShellReturnMap p A y,hclear ?_,(lowShellReturnMap p A).symm_apply_apply y⟩
    rw [mem_closedBall,lowShellReturnMap_apply,dist_eq_norm,add_sub_cancel_left]
    have hyn : ‖y‖≤r/L := by simpa only [mem_closedBall,dist_zero_right] using hy
    calc
      ‖A.symm y‖≤L*‖y‖ := (A.symm.toContinuousLinearMap.le_opNorm y).trans
        (mul_le_mul_of_nonneg_right hAi (norm_nonneg _))
      _≤L*(r/L) := mul_le_mul_of_nonneg_left hyn hL.le
      _=r := by field_simp [hL.ne']

/-- The fixed translation of Q is exactly compensated in the moving
shell centre. This identity is valid for every xi, not only vertices. -/
theorem lowShell_recenter_identity (a q ξ : E d) (A : E d ≃L[ℝ] E d)
    (σ : ℝ) (hσ : 0<σ) :
    lowShellReturnMap (a+σ • A.symm q) A (σ • (ξ-q))=
      lowAffineInsertion a A σ hσ ξ := by
  simp only [lowShellReturnMap_apply,lowAffineInsertion_apply,map_smul,map_sub,smul_sub]
  abel

theorem lowShell_scaledReturn_face (a : E d) (A : E d ≃L[ℝ] E d)
    (σ : ℝ) (hσ : 0<σ) (s : Finset (E d)) :
    (s.image (scalarBoundaryMap σ)).image (lowShellReturnMap a A).toAffineMap=
      s.image (lowAffineInsertion a A σ hσ).toAffineMap := by
  rw [Finset.image_image]
  congr 1
  funext ξ
  simp only [AffineEquiv.coe_toAffineMap,AffineEquiv.coe_coe,Function.comp_apply,scalarBoundaryMap_apply,lowShellReturnMap_apply,
    lowAffineInsertion_apply,map_smul]

theorem lowShell_recenter_face (a q : E d) (A : E d ≃L[ℝ] E d)
    (σ : ℝ) (hσ : 0<σ) (s : Finset (E d)) :
    ((s.image (referenceTranslation (-q)).toAffineMap).image (scalarBoundaryMap σ)).image
      (lowShellReturnMap (a+σ • A.symm q) A).toAffineMap=
        s.image (lowAffineInsertion a A σ hσ).toAffineMap := by
  simp only [Finset.image_image]
  congr 1
  funext ξ
  simp only [AffineEquiv.coe_toAffineMap,AffineEquiv.coe_coe,Function.comp_apply,referenceTranslation_apply,scalarBoundaryMap_apply]
  rw [show -q+ξ=ξ-q by abel]
  exact lowShell_recenter_identity a q ξ A σ hσ

theorem lowShell_recenter_clearance {S : Set (E d)} {a q : E d}
    (A : E d ≃L[ℝ] E d) {σ r L : ℝ} (hσ : 0≤σ) (hL : 0≤L)
    (hAi : ‖A.symm.toContinuousLinearMap‖≤L)
    (hclear : closedBall a r⊆S) (hsmall : σ*L*‖q‖≤r/4) :
    closedBall (a+σ • A.symm q) (3*r/4)⊆S := by
  intro y hy
  apply hclear
  have hshift : dist (a+σ • A.symm q) a≤σ*L*‖q‖ := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hσ]
    exact (mul_le_mul_of_nonneg_left
      ((A.symm.toContinuousLinearMap.le_opNorm q).trans
        (mul_le_mul_of_nonneg_right hAi (norm_nonneg q))) hσ).trans_eq (by ring)
  have ht := dist_triangle y (a+σ • A.symm q) a
  change dist y (a+σ • A.symm q)≤3*r/4 at hy
  change dist y a≤r
  linarith

/-- Uniform metric transport under a genuine global homeomorphism.
The inradius inequality is proved by transporting every actual contained
ball, so it controls the supremal physical inradius used by the meshes. -/
theorem lowShell_homeomorph_metric_bounds [NeZero d]
    (f : E d ≃ₜ E d) {L : ℝ} (hL : 0<L)
    (hf : LipschitzWith ⟨L,hL.le⟩ f)
    (hi : LipschitzWith ⟨L,hL.le⟩ f.symm) {S : Set (E d)}
    (hne : S.Nonempty) (hS : Bornology.IsBounded S) :
    diam S/L≤diam (f '' S) ∧ diam (f '' S)≤L*diam S ∧
      physicalInradius S/L≤physicalInradius (f '' S) := by
  have hbounded := hf.isBounded_image hS
  have h1 := hf.diam_image_le S hS
  have h2 := hi.diam_image_le (f '' S) hbounded
  rw [← Set.image_comp] at h2
  simp only [Homeomorph.symm_comp_self,Set.image_id] at h2
  refine ⟨(div_le_iff₀ hL).mpr (by simpa only [mul_comm] using! h2),h1,?_⟩
  apply (div_le_iff₀ hL).mpr
  apply csSup_le (inscribedRadii_nonempty hne)
  rintro r ⟨hr,c,hc⟩
  have hball : closedBall (f c) (r/L)⊆f '' S := by
    intro z hz
    refine ⟨f.symm z,hc ?_,f.apply_symm_apply z⟩
    have hdist := hi.dist_le_mul z (f c)
    rw [f.symm_apply_apply] at hdist
    rw [mem_closedBall] at hz ⊢
    have hprod := mul_le_mul_of_nonneg_left hz hL.le
    have hcancel : L*(r/L)=r := by field_simp [hL.ne']
    exact hdist.trans (hprod.trans_eq hcancel)
  have hrad := le_physicalInradius_of_closedBall hbounded (div_nonneg hr hL.le) hball
  exact (div_le_iff₀ hL).mp hrad

/-- A full affine image of an actual fitted mesh inherits a true
minimum lower bound and a uniform shape ceiling. -/
theorem lowShell_affineMesh_minimum_shape [NeZero d]
    {Q : TopologicalSpace.Opens (E d)} (R : BoundaryFittedMesh Q)
    (hne : (Q : Set (E d)).Nonempty) (e : E d ≃ᵃ[ℝ] E d)
    {L κ : ℝ} (hL : 0<L)
    (hf : LipschitzWith ⟨L,hL.le⟩ e) (hi : LipschitzWith ⟨L,hL.le⟩ e.symm)
    (hshape : R.ShapeBound κ) :
    R.minDiameter/L≤(referenceAffineMesh e R).minDiameter ∧
      (referenceAffineMesh e R).ShapeBound (L^2*κ) := by
  let F := referenceAffineMesh e R
  have hneF : (referenceAffineOpen e Q : Set (E d)).Nonempty := hne.image e
  have hcell (s : simplicialTopCells R.complex) :
      diam (simplicialTopCellHull R.complex s)/L≤
          diam (simplicialTopCellHull F.complex (referenceAffineTopCell e R s)) ∧
        diam (simplicialTopCellHull F.complex (referenceAffineTopCell e R s))≤
          L*diam (simplicialTopCellHull R.complex s) ∧
        physicalInradius (simplicialTopCellHull R.complex s)/L≤
          physicalInradius (simplicialTopCellHull F.complex (referenceAffineTopCell e R s)) := by
    rw [referenceAffineTopCell_hull]
    exact lowShell_homeomorph_metric_bounds e.toHomeomorphOfFiniteDimensional hL hf hi
      (by
        obtain ⟨x,hx⟩ := R.complex.nonempty_of_mem_faces s.property.1
        exact ⟨x,subset_convexHull ℝ _ hx⟩)
      (simplicialTopCellHull_isCompact R.complex s).isBounded
  constructor
  · obtain ⟨t,ht⟩ := (F.minDiameter_isLeast hneF).1
    obtain ⟨s,rfl⟩ := (referenceAffineTopCell_bijective e R).2 t
    rw [← ht]
    exact (div_le_div_of_nonneg_right ((R.minDiameter_isLeast hne).2 ⟨s,rfl⟩) hL.le).trans
      (hcell s).1
  · intro t
    obtain ⟨s,rfl⟩ := (referenceAffineTopCell_bijective e R).2 t
    obtain ⟨hlo,hhi,hri⟩ := hcell s
    obtain ⟨hr,hs⟩ := hshape s
    have hrF := (div_pos hr hL).trans_le hri
    refine ⟨hrF,?_⟩
    apply (div_le_iff₀ hrF).mpr
    have hκ : 0≤κ := (div_nonneg diam_nonneg hr.le).trans hs
    have hold := (div_le_iff₀ hr).mp hs
    have hrad := (div_le_iff₀ hL).mp hri
    calc
      _≤L*diam (simplicialTopCellHull R.complex s) := hhi
      _≤L*(κ*physicalInradius (simplicialTopCellHull R.complex s)) :=
        mul_le_mul_of_nonneg_left hold hL.le
      _≤L*(κ*(physicalInradius
          (simplicialTopCellHull F.complex (referenceAffineTopCell e R s))*L)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrad hκ) hL.le
      _=L^2*κ*physicalInradius
          (simplicialTopCellHull F.complex (referenceAffineTopCell e R s)) := by ring

end RitzPk.Completion.Geometry.Host
