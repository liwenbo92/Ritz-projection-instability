import RitzPk.Completion.Public.RegularFirstBounds
import RitzPk.Completion.Public.RegularVolumeModulus
import RitzPk.Completion.Geometry.SuppliedFamilyInteriorHosts
import RitzPk.Completion.Geometry.HigherHolder
import RitzPk.Completion.Geometry.InverseRepresentatives

/-!
# Inverse derivative oscillation and second derivatives on the physical cell

Use the reciprocal identity for two distinct first derivatives. At exponent
one, its Lipschitz consequence gives the inverse Hessian on the physical
interior, hence on the closed cell by continuity. No segment between two
physical points is required to stay inside a possibly curved cell.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical

open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzPk.Completion.Geometry Set Metric Filter
open scoped Topology NNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Difference of reciprocals with the two inverse factors kept separate. -/
theorem reciprocal_difference (A B : E d ≃L[ℝ] E d) :
    ‖A.symm.toContinuousLinearMap - B.symm.toContinuousLinearMap‖ ≤
      ‖A.symm.toContinuousLinearMap‖ *
        (‖A.toContinuousLinearMap - B.toContinuousLinearMap‖ *
          ‖B.symm.toContinuousLinearMap‖) := by
  have he : A.symm.toContinuousLinearMap - B.symm.toContinuousLinearMap =
      A.symm.toContinuousLinearMap.comp
        ((B.toContinuousLinearMap - A.toContinuousLinearMap).comp B.symm.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext
    intro v
    change A.symm v - B.symm v = A.symm (B (B.symm v) - A (B.symm v))
    rw [B.apply_symm_apply,map_sub,A.symm_apply_apply]
  rw [he,norm_sub_rev A.toContinuousLinearMap B.toContinuousLinearMap]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))

theorem reciprocal_scale {C L h α r : ℝ} (hC : 0 < C) (hL : 0 < L)
    (hh : 0 < h) (hu : h ≤ 1) (ha : 0 ≤ α) (hr : 0 ≤ r) :
    (h/L)⁻¹ * (C*h^((1:ℝ)+α) * ((h/L)⁻¹*r)^α * (h/L)⁻¹) ≤
      C*L^2*L^α * h^(-((1:ℝ)+α)) * r^α := by
  have hp : h^α ≤ 1 := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow hh.le hu ha
  have hsmall : h⁻¹ ≤ h^(-((1:ℝ)+α)) := by
    calc
      _ = h^(-((1:ℝ)+α)) * h^α := by
        rw [← Real.rpow_add hh,show -((1:ℝ)+α)+α = -1 by ring,Real.rpow_neg hh.le,Real.rpow_one]
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hp
  calc
    _ = C*L^2*L^α * h⁻¹ * r^α := by
      rw [inv_div,Real.mul_rpow (div_pos hL hh).le hr,Real.div_rpow hL.le hh.le,
        Real.rpow_add hh,Real.rpow_one]
      have hpow := Real.rpow_pos_of_pos hh α
      field_simp [hpow.ne',hh.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsmall (by positivity)) (by positivity)

def ForwardOscillation (M : ℕ → MappedMesh Ω) (α : ℝ) (G : RegularGeometryConstants) : Prop :=
  ∀ J i x, x ∈ ((M J).T i).refCell → ∀ y ∈ ((M J).T i).refCell,
    ‖fderiv ℝ ((M J).T i).forward x - fderiv ℝ ((M J).T i).forward y‖ ≤
      G.forward 2 * diam ((M J).T i).cell ^ ((1:ℝ)+α) * dist x y ^ α

def first_holder_bounds (hd : 0 < d) (M : ℕ → MappedMesh Ω) (G : RegularGeometryConstants)
    (h : ∀ J, (M J).MetricBounds G.metric)
    (f : ∀ J i, RegularCellExtension ((M J).T i) 1)
    (g : ∀ J i, InverseRegularCellExtension ((M J).T i) 1)
    (hf : G.metric ≤ G.forward 1) (hg : G.metric ≤ G.inverse 1)
    {α : ℝ} (ha : 0 ≤ α) (hu : ∀ J i, diam ((M J).T i).cell ≤ 1)
    (ho : ForwardOscillation M α G)
    (hb : G.forward 2 * G.metric^2 * G.metric^α ≤ G.inverse 2) :
    NormalizedHolderMaps M 1 α G where
  toNormalizedRegularMaps := first_bounds hd M G h f g hf hg
  forwardHolder := by
    intro J i x hx y hy
    rw [first_difference_norm, Nat.cast_one]
    exact ho J i x hx y hy
  inverseHolder := by
    intro J i x hx y hy
    rw [first_difference_norm,Nat.cast_one]
    let T := (M J).T i
    let r := diam T.cell
    have hr : 0 < r := FixedChart.cell_diameter_pos hd (M J) i
    have hc : T.refCell ⊆ closure (interior T.refCell) :=
      (FixedHost.referenceOpen_closure (M J) i).symm.subset
    have hx' := T.mapsInverse hx
    have hy' := T.mapsInverse hy
    obtain ⟨A,hA⟩ := (f J i).nonsingular _ hx'
    obtain ⟨B,hB⟩ := (f J i).nonsingular _ hy'
    have ha' := inverse_at_forward T hc (f J i) (g J i) hx' A hA
    have hb' := inverse_at_forward T hc (f J i) (g J i) hy' B hB
    rw [T.rightInverse hx] at ha'
    rw [T.rightInverse hy] at hb'
    have hdist : dist (T.inverse x) (T.inverse y) ≤ (r/G.metric)⁻¹ * dist x y := by
      rw [← div_eq_inv_mul,le_div_iff₀ (div_pos hr G.metric_pos),mul_comm]
      have hl := ((h J).2 i _ hx' _ hy').1
      change r / G.metric * dist (T.inverse x) (T.inverse y) ≤
        dist (T.forward (T.inverse x)) (T.forward (T.inverse y)) at hl
      rwa [T.rightInverse hx,T.rightInverse hy] at hl
    have huA := (first_operator_bounds hd (M J) (h J) i (f J i) hx' A hA).2
    have huB := (first_operator_bounds hd (M J) (h J) i (f J i) hy' B hB).2
    have hdiff := ho J i _ hx' _ hy'
    rw [hA,hB] at hdiff
    rw [ha',hb']
    apply (reciprocal_difference A B).trans
    have hs := reciprocal_scale (G.forward_pos 2) G.metric_pos hr (hu J i) ha
      (show 0 ≤ dist x y from dist_nonneg)
    refine le_trans ?_ (hs.trans ?_)
    · have hpos := G.forward_pos 2
      have hmet := G.metric_pos
      have hdiff' := hdiff.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg hdist ha)
        (mul_nonneg hpos.le (Real.rpow_nonneg hr.le _)))
      exact mul_le_mul huA (mul_le_mul hdiff' huB (norm_nonneg _)
        ((norm_nonneg _).trans hdiff')) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (inv_pos.mpr (div_pos hr hmet)).le
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hr.le _))
        (Real.rpow_nonneg dist_nonneg _)

/-- Ambient second derivatives can be recovered from the derivative
Lipschitz estimate on a set with dense interior. -/
theorem hessian_norm_eq (F : E d → E d) (x : E d) :
    ‖iteratedFDeriv ℝ 2 F x‖ = ‖fderiv ℝ (fderiv ℝ F) x‖ := by
  change ‖iteratedFDeriv ℝ (1+1) F x‖ = _
  rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,LinearIsometryEquiv.norm_map,
    norm_iteratedFDeriv_one]

theorem derivative_closed {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : Set (E d)} (hdense : K ⊆ closure (interior K))
    {F : E d → Y} (hf : ∀ x ∈ K, ContDiffAt ℝ 1 F x)
    {L : ℝ} (hL : 0 ≤ L) (hl : ∀ x ∈ K, ∀ y ∈ K, dist (F x) (F y) ≤ L * dist x y)
    {x : E d} (hx : x ∈ K) : ‖fderiv ℝ F x‖ ≤ L := by
  haveI : (𝓝[interior K] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hdense hx)
  have hcont : ContinuousAt (fderiv ℝ F) x :=
    (HigherHolder.derivative (n := 0) (x := x) (f := F) (by simpa using hf x hx)).continuousAt
  have ht : Tendsto (fun y => ‖fderiv ℝ F y‖) (𝓝[interior K] x) (𝓝 ‖fderiv ℝ F x‖) :=
    hcont.norm.continuousWithinAt
  have hLip : LipschitzOnWith ⟨L,hL⟩ F K := LipschitzOnWith.of_dist_le_mul hl
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp hy) hLip

theorem physical_dense (M : MappedMesh Ω) (i : Fin M.n) (f : RegularCellExtension (M.T i) 1) :
    (M.T i).cell ⊆ closure (interior (M.T i).cell) := by
  refine (SuppliedFamily.original_cell_closure_interior_image M i).symm.subset.trans
    (closure_mono ?_)
  rintro _ ⟨x,hx,rfl⟩
  have hx' := interior_subset hx
  obtain ⟨A,hA⟩ := f.nonsingular x hx'
  have h : ContDiffAt ℝ 1 (M.T i).forward x := by
    simpa using f.regular.contDiffAt (f.neighborhood_open.mem_nhds (f.contains hx'))
  have hD : HasFDerivAt (M.T i).forward A.toContinuousLinearMap x := by
    rw [← hA]
    exact (h.differentiableAt one_ne_zero).hasFDerivAt
  let J := ContDiffAt.toOpenPartialHomeomorph (M.T i).forward (f' := A) h hD one_ne_zero
  have hJ : x ∈ J.source :=
    ContDiffAt.mem_toOpenPartialHomeomorph_source (f' := A) h hD one_ne_zero
  have ho : IsOpen ((M.T i).forward '' (J.source ∩ interior (M.T i).refCell)) :=
    J.isOpen_image_of_subset_source (J.open_source.inter isOpen_interior) inter_subset_left
  refine interior_maximal ?_ ho ⟨x,⟨hJ,hx⟩,rfl⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (M.T i).mapsForward (interior_subset hz.2)

def ForwardHessian (M : ℕ → MappedMesh Ω) (G : RegularGeometryConstants) : Prop :=
  ∀ J i x, x ∈ ((M J).T i).refCell →
    ‖iteratedFDeriv ℝ 2 ((M J).T i).forward x‖ ≤ G.forward 2 * diam ((M J).T i).cell ^ 2

theorem hessian_iff_oscillation (M : ℕ → MappedMesh Ω) (G : RegularGeometryConstants)
    (f : ∀ J i, RegularCellExtension ((M J).T i) 2) :
    ForwardHessian M G ↔ ForwardOscillation M 1 G := by
  have hc (J : ℕ) (i : Fin (M J).n) (x : E d) (hx : x ∈ ((M J).T i).refCell) :
      ContDiffAt ℝ 1 (fderiv ℝ ((M J).T i).forward) x := by
    let u := f J i
    simpa using HigherHolder.derivative (n := 1)
      (u.regular.contDiffAt (u.neighborhood_open.mem_nhds (u.contains hx)))
  constructor
  · intro hb J i x hx y hy
    have hcv : Convex ℝ ((M J).T i).refCell := by
      rw [(M J).refSimplex]
      exact convex_convexHull ℝ _
    have hbound (z : E d) (hz : z ∈ ((M J).T i).refCell) :
        ‖fderiv ℝ (fderiv ℝ ((M J).T i).forward) z‖ ≤
          G.forward 2 * diam ((M J).T i).cell ^ 2 := by
      rw [← hessian_norm_eq]
      exact hb J i z hz
    rw [show (1:ℝ)+1 = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one]
    simpa only [dist_eq_norm] using hcv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => ((hc J i z hz).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
      hbound hy hx
  · intro h J i x hx
    rw [hessian_norm_eq]
    refine derivative_closed (FixedHost.referenceOpen_closure (M J) i).symm.subset
      (hc J i) (mul_nonneg (G.forward_pos 2).le (sq_nonneg _)) ?_ hx
    intro y hy z hz
    have hv := h J i y hy z hz
    rw [show (1:ℝ)+1 = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one] at hv
    rw [dist_eq_norm]
    exact hv

def inverse_first_extension {T : MappedCell d} {m : ℕ}
    (g : InverseRegularCellExtension T m) (hm : 1 ≤ m) : InverseRegularCellExtension T 1 where
  neighborhood := g.neighborhood
  neighborhood_open := g.neighborhood_open
  contains := g.contains
  regular := g.regular.of_le (by exact_mod_cast hm)

def second_bounds (hd : 0 < d) (M : ℕ → MappedMesh Ω) (G : RegularGeometryConstants)
    (h : ∀ J, (M J).MetricBounds G.metric)
    (f : ∀ J i, RegularCellExtension ((M J).T i) 2)
    (g : ∀ J i, InverseRegularCellExtension ((M J).T i) 2)
    (hf : G.metric ≤ G.forward 1) (hg : G.metric ≤ G.inverse 1)
    (hu : ∀ J i, diam ((M J).T i).cell ≤ 1) (ho : ForwardHessian M G)
    (hb : G.forward 2 * G.metric^2 * G.metric ≤ G.inverse 2) :
    NormalizedRegularMaps M 2 G := by
  let f₁ := fun J i => first_extension (f J i) (by decide)
  let g₁ := fun J i => inverse_first_extension (g J i) (by decide)
  let H := first_holder_bounds hd M G h f₁ g₁ hf hg (α := 1) zero_le_one hu
    ((hessian_iff_oscillation M G f).mp ho) (by simpa only [Real.rpow_one] using hb)
  refine ⟨f,g,h,H.jacobian,?_,?_⟩
  · intro r hr ht
    rcases (by omega : r = 1 ∨ r = 2) with rfl | rfl
    · exact H.forwardBound 1 le_rfl le_rfl
    · exact ho
  · intro r hr ht
    rcases (by omega : r = 1 ∨ r = 2) with rfl | rfl
    · exact H.inverseBound 1 le_rfl le_rfl
    intro J i x hx
    rw [hessian_norm_eq]
    let T := (M J).T i
    have hc (z : E d) (hz : z ∈ T.cell) : ContDiffAt ℝ 1 (fderiv ℝ T.inverse) z := by
      let u := g J i
      simpa using HigherHolder.derivative (n := 1)
        (u.regular.contDiffAt (u.neighborhood_open.mem_nhds (u.contains hz)))
    refine derivative_closed (physical_dense (M J) i (f₁ J i)) hc
      (mul_nonneg (G.inverse_pos 2).le (Real.rpow_nonneg diam_nonneg _)) ?_ hx
    intro y hy z hz
    have hv := H.inverseHolder J i y hy z hz
    rw [first_difference_norm,Nat.cast_one,Real.rpow_one,
      show (1:ℝ)+1 = ((2:ℕ):ℝ) by norm_num] at hv
    rw [dist_eq_norm]
    exact hv

end RitzPk.Completion.Public.RegularPhysical
