import RitzPk.Completion.Geometry.SuppliedNormalizedPlacement

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentFixed
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped Classical NNReal

variable {d : ℕ}

/-- One fixed affine reference change between two actual bases has a
single two-sided bound, chosen before every shrinking host. -/
theorem basisChange_bounds (hd : 0<d)
    (q b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    ∃ C : ℝ,0<C ∧ ∀x y : E d,
      dist x y/C≤dist (AffineSimplexNormalization.basisEquiv q b x)
        (AffineSimplexNormalization.basisEquiv q b y) ∧
      dist (AffineSimplexNormalization.basisEquiv q b x)
        (AffineSimplexNormalization.basisEquiv q b y)≤C*dist x y := by
  letI : NeZero d := ⟨hd.ne'⟩
  let D : ℝ := diam (affineBasisHull b)
  let r : ℝ := physicalInradius (affineBasisHull b)
  have hr : 0<r := physicalInradius_pos_of_nonempty_interior
    (affineBasisHull_isCompact b).isBounded (affineBasisHull_interior_nonempty b)
  let κ : ℝ := D/r+1
  have hκ : 0<κ := add_pos_of_nonneg_of_pos (div_nonneg diam_nonneg hr.le) zero_lt_one
  have hshape : D/r≤κ := le_add_of_nonneg_right zero_le_one
  have hD : 0<D := (AffineSimplexNormalization.physical_ball_of_shape hd b hκ hr hshape).1
  obtain ⟨a,ha,hbound⟩ := AffineSimplexNormalization.exists_uniform_normalization hd q κ hκ
  let C : ℝ := a*D+a/D
  refine ⟨C,add_pos (mul_pos ha hD) (div_pos ha hD),?_⟩
  intro x y
  have h := hbound b hr hshape x y
  constructor
  · calc
      _≤dist x y/(a/D) := div_le_div_of_nonneg_left dist_nonneg
        (div_pos ha hD) (le_add_of_nonneg_left (mul_pos ha hD).le)
      _=(D/a)*dist x y := by field_simp [ha.ne',hD.ne'] <;> ring
      _≤_ := h.1
  · exact h.2.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (div_pos ha hD).le) dist_nonneg)

/-- A whole homeomorphism transports actual inscribed balls. Its forward
and inverse Lipschitz constants need not agree. -/
theorem homeomorph_metric_bounds_two [NeZero d]
    (f : E d≃ₜE d) {Lf Li : ℝ} (hfpos : 0<Lf) (hipos : 0<Li)
    (hf : LipschitzWith ⟨Lf,hfpos.le⟩ f)
    (hi : LipschitzWith ⟨Li,hipos.le⟩ f.symm)
    {K : Set (E d)} (hne : K.Nonempty) (hK : Bornology.IsBounded K) :
    diam K/Li≤diam (f '' K) ∧ diam (f '' K)≤Lf*diam K ∧
      physicalInradius K/Li≤physicalInradius (f '' K) := by
  have hbounded := hf.isBounded_image hK
  have hupper := hf.diam_image_le K hK
  have hlower := hi.diam_image_le (f '' K) hbounded
  rw [←Set.image_comp] at hlower
  simp only [Homeomorph.symm_comp_self,Set.image_id] at hlower
  change diam K ≤ Li * diam (f '' K) at hlower
  refine ⟨(div_le_iff₀ hipos).mpr (hlower.trans_eq (mul_comm _ _)),hupper,?_⟩
  apply (div_le_iff₀ hipos).mpr
  apply csSup_le (inscribedRadii_nonempty hne)
  rintro r ⟨hr,c,hc⟩
  have hball : closedBall (f c) (r/Li)⊆f '' K := by
    intro z hz
    refine ⟨f.symm z,hc ?_,f.apply_symm_apply z⟩
    have hdist := hi.dist_le_mul z (f c)
    rw [f.symm_apply_apply] at hdist
    rw [mem_closedBall] at hz ⊢
    have hprod := mul_le_mul_of_nonneg_left hz hipos.le
    have hcancel : Li*(r/Li)=r := by field_simp [hipos.ne']
    exact hdist.trans (hprod.trans_eq hcancel)
  have hrad := le_physicalInradius_of_closedBall hbounded (div_nonneg hr hipos.le) hball
  exact (div_le_iff₀ hipos).mp hrad

/-- The literal affine image mesh has a minimum controlled by the inverse
constant and shape controlled by the product of the two constants. -/
theorem affineMesh_minimum_shape_two [NeZero d]
    {Q : TopologicalSpace.Opens (E d)} (F : BoundaryFittedMesh Q)
    (hne : (Q:Set (E d)).Nonempty) (e : E d≃ᵃ[ℝ]E d)
    {Lf Li κ : ℝ} (hfpos : 0<Lf) (hipos : 0<Li)
    (hf : LipschitzWith ⟨Lf,hfpos.le⟩ e)
    (hi : LipschitzWith ⟨Li,hipos.le⟩ e.symm) (hshape : F.ShapeBound κ) :
    F.minDiameter/Li≤(Host.referenceAffineMesh e F).minDiameter ∧
      (Host.referenceAffineMesh e F).ShapeBound (Lf*Li*κ) := by
  let G := Host.referenceAffineMesh e F
  have hneG : (Host.referenceAffineOpen e Q:Set (E d)).Nonempty := hne.image e
  have hcell (s : simplicialTopCells F.complex) := homeomorph_metric_bounds_two
    e.toHomeomorphOfFiniteDimensional hfpos hipos hf hi
    (show (simplicialTopCellHull F.complex s).Nonempty from by
      obtain ⟨x,hx⟩ := F.complex.nonempty_of_mem_faces s.property.1
      exact ⟨x,subset_convexHull ℝ _ hx⟩)
    (simplicialTopCellHull_isCompact F.complex s).isBounded
  constructor
  · obtain ⟨t,ht⟩ := (G.minDiameter_isLeast hneG).1
    obtain ⟨s,rfl⟩ := (Host.referenceAffineTopCell_bijective e F).2 t
    rw [←ht]
    dsimp only
    erw [Host.referenceAffineTopCell_hull e F s]
    exact (div_le_div_of_nonneg_right ((F.minDiameter_isLeast hne).2 ⟨s,rfl⟩) hipos.le).trans
      (hcell s).1
  · intro t
    obtain ⟨s,rfl⟩ := (Host.referenceAffineTopCell_bijective e F).2 t
    erw [Host.referenceAffineTopCell_hull]
    obtain ⟨hlo,hhi,hri⟩ := hcell s
    obtain ⟨hr,hs⟩ := hshape s
    have hrG := (div_pos hr hipos).trans_le hri
    refine ⟨hrG,?_⟩
    apply (div_le_iff₀ hrG).mpr
    have hκ : 0≤κ := (div_nonneg diam_nonneg hr.le).trans hs
    have hold := (div_le_iff₀ hr).mp hs
    have hrad := (div_le_iff₀ hipos).mp hri
    calc
      _≤Lf*diam (simplicialTopCellHull F.complex s) := hhi
      _≤Lf*(κ*physicalInradius (simplicialTopCellHull F.complex s)) :=
        mul_le_mul_of_nonneg_left hold hfpos.le
      _≤Lf*(κ*(physicalInradius (e '' simplicialTopCellHull F.complex s)*Li)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrad hκ) hfpos.le
      _=_ := by change _ = Lf*Li*κ*physicalInradius (e '' simplicialTopCellHull F.complex s); ring

/-- The scaling factors cancel in shape exactly. The actual original
reference scale is retained in the minimum. -/
theorem scaled_affineMesh_bounds [NeZero d]
    {Q : TopologicalSpace.Opens (E d)} (F : BoundaryFittedMesh Q)
    (hne : (Q:Set (E d)).Nonempty) (e : E d≃ᵃ[ℝ]E d)
    {δ C κ : ℝ} (hδ : 0<δ) (hC : 0<C)
    (he : ∀x y, (δ/C)*dist x y≤dist (e x) (e y) ∧
      dist (e x) (e y)≤(δ*C)*dist x y) (hshape : F.ShapeBound κ) :
    (δ/C)*F.minDiameter≤(Host.referenceAffineMesh e F).minDiameter ∧
      (Host.referenceAffineMesh e F).ShapeBound (C^2*κ) := by
  have hf : LipschitzWith ⟨δ*C,(mul_pos hδ hC).le⟩ e :=
    LipschitzWith.of_dist_le_mul (fun x y=>(he x y).2)
  have hi : LipschitzWith ⟨C/δ,(div_pos hC hδ).le⟩ e.symm := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := (he (e.symm x) (e.symm y)).1
    simp only [AffineEquiv.apply_symm_apply] at h
    change dist (e.symm x) (e.symm y) ≤ (C/δ) * dist x y
    have hh : dist (e.symm x) (e.symm y) ≤ dist x y/(δ/C) := (le_div_iff₀ (div_pos hδ hC)).mpr (by rw [mul_comm];exact h)
    exact hh.trans_eq (by field_simp [hC.ne',hδ.ne'] <;> ring)
  have h := affineMesh_minimum_shape_two F hne e (mul_pos hδ hC) (div_pos hC hδ) hf hi hshape
  have hmin : F.minDiameter/(C/δ)=(δ/C)*F.minDiameter := by field_simp [hC.ne',hδ.ne'] <;> ring
  have hshapeEq : (δ*C)*(C/δ)*κ=C^2*κ := by field_simp [hδ.ne'] <;> ring
  exact ⟨hmin ▸ h.1,hshapeEq ▸ h.2⟩

end RitzPk.Completion.Geometry.PersistentFixed
