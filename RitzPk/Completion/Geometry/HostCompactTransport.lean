import RitzPk.Completion.Geometry.HostDerivativeGate
import RitzPk.Completion.Geometry.HostDifferencePairing
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped Classical NNReal ENNReal Topology

variable {d : ℕ}

/-- A genuine zero extension through an arbitrary closed physical set.
The set need not be convex or have a regular boundary. -/
theorem closed_indicator_lipschitz {S : Set (E d)} (hS : IsClosed S)
    {f : E d → ℝ} {C : ℝ≥0} (hf : LipschitzOnWith C f S)
    (hz : EqOn f 0 (frontier S)) : LipschitzWith C (S.indicator f) := by
  have hcross : ∀ x∈S, ∀ y, y∉S → dist (f x) 0≤(C:ℝ)*dist x y := by
    intro x hx y hy
    have hproper : S≠univ := by
      intro he
      exact hy (he.symm ▸ mem_univ y)
    obtain ⟨z,hzFront,hdist⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hproper
    have hzS : z∈S := hS.closure_eq ▸ frontier_subset_closure hzFront
    have hdistLe : dist x z≤dist x y := by
      rw [← hdist]
      exact infDist_le_dist_of_mem hy
    calc
      dist (f x) 0=dist (f x) (f z) := by rw [hz hzFront]; rfl
      _≤(C:ℝ)*dist x z := hf.dist_le_mul x hx z hzS
      _≤(C:ℝ)*dist x y := mul_le_mul_of_nonneg_left hdistLe C.2
  apply LipschitzWith.of_dist_le_mul
  intro x y
  by_cases hx : x∈S
  · by_cases hy : y∈S
    · simpa only [indicator_of_mem hx,indicator_of_mem hy] using hf.dist_le_mul x hx y hy
    · simpa only [indicator_of_mem hx,indicator_of_notMem hy] using hcross x hx y hy
  · by_cases hy : y∈S
    · simpa only [indicator_of_notMem hx,indicator_of_mem hy,dist_comm] using hcross y hy x hx
    · simpa only [indicator_of_notMem hx,indicator_of_notMem hy,dist_self] using!
        mul_nonneg C.2 (dist_nonneg : 0≤dist x y)

/-- Literal physical push; no new chart is selected. -/
def compactChartPush (T : MappedCell d) (f : E d → ℝ) : E d → ℝ :=
  T.cell.indicator (fun x => f (T.inverse x))

theorem compactChartPush_on_cell (T : MappedCell d) (f : E d → ℝ)
    {x : E d} (hx : x∈T.cell) : compactChartPush T f x=f (T.inverse x) :=
  indicator_of_mem hx _

theorem compactChartPush_outside (T : MappedCell d) (f : E d → ℝ)
    {x : E d} (hx : x∉T.cell) : compactChartPush T f x=0 :=
  indicator_of_notMem hx _

theorem compactChartPush_on_forward (T : MappedCell d) (f : E d → ℝ)
    {y : E d} (hy : y∈T.refCell) : compactChartPush T f (T.forward y)=f y := by
  rw [compactChartPush_on_cell T f (T.mapsForward hy),T.leftInverse hy]

/-- The whole topological support lies in the actual image of the
original support. The image is compact by continuity on the real cell. -/
theorem compactChartPush_support (T : MappedCell d) {f : E d → ℝ}
    (hs : HasCompactSupport f) (hin : tsupport f⊆interior T.refCell) :
    tsupport (compactChartPush T f)⊆T.forward '' tsupport f := by
  have hcompact : IsCompact (T.forward '' tsupport f) :=
    hs.isCompact.image_of_continuousOn
      (T.forwardCont.mono (hin.trans interior_subset))
  apply closure_minimal _ hcompact.isClosed
  intro x hx
  have hxCell : x∈T.cell := by
    by_contra h
    exact hx (compactChartPush_outside T f h)
  have hfx : f (T.inverse x)≠0 := by
    intro hz
    exact hx ((compactChartPush_on_cell T f hxCell).trans hz)
  exact ⟨T.inverse x,subset_tsupport f hfx,T.rightInverse hxCell⟩

theorem compactChartPush_compact (T : MappedCell d) {f : E d → ℝ}
    (hs : HasCompactSupport f) (hin : tsupport f⊆interior T.refCell) :
    HasCompactSupport (compactChartPush T f) :=
  (hs.isCompact.image_of_continuousOn
    (T.forwardCont.mono (hin.trans interior_subset))).of_isClosed_subset
      (isClosed_tsupport _) (compactChartPush_support T hs hin)

theorem compactChartPush_support_interior (T : MappedCell d)
    (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
    {f : E d → ℝ} (hs : HasCompactSupport f)
    (hin : tsupport f⊆interior T.refCell) :
    tsupport (compactChartPush T f)⊆interior T.cell := by
  rintro x hx
  obtain ⟨y,hy,rfl⟩ := compactChartPush_support T hs hin hx
  exact hF (hin hy)

/-- Strict reference support forces the actual inverse composition to
vanish on every physical frontier point. No inverse interior assertion
or regularity of the physical frontier is required. -/
theorem compactChartPush_frontier_zero (T : MappedCell d)
    (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
    {f : E d → ℝ} (hin : tsupport f⊆interior T.refCell) :
    EqOn (fun x => f (T.inverse x)) 0 (frontier T.cell) := by
  intro x hx
  have hxCell : x∈T.cell := T.compactCell.isClosed.closure_eq ▸ hx.1
  apply image_eq_zero_of_notMem_tsupport
  intro hs
  have hinside := hF (hin hs)
  rw [T.rightInverse hxCell] at hinside
  exact hx.2 hinside

/-- Actual global Lipschitz control of the literal zero extension.
Only the original inverse Lipschitz bound is used. -/
theorem compactChartPush_lipschitz (T : MappedCell d) {L : ℝ}
    (hT : ClosedCellBiLipschitz T L)
    (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
    {f : E d → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f)
    (hin : tsupport f⊆interior T.refCell) :
    LipschitzWith (C*⟨L,hT.1.le⟩) (compactChartPush T f) := by
  apply closed_indicator_lipschitz T.compactCell.isClosed
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    calc
      dist (f (T.inverse x)) (f (T.inverse y))≤(C:ℝ)*dist (T.inverse x) (T.inverse y) :=
        hf.dist_le_mul _ _
      _≤(C:ℝ)*(L*dist x y) := mul_le_mul_of_nonneg_left
        ((closedCell_inverse_lipschitz T hT).dist_le_mul x hx y hy) C.2
      _=↑(C*⟨L,hT.1.le⟩)*dist x y := by rw [NNReal.coe_mul]; exact (mul_assoc _ _ _).symm
  · exact compactChartPush_frontier_zero T hF hin

theorem compactChartPush_abs_le (T : MappedCell d) (f : E d → ℝ)
    {B : ℝ} (hB : 0≤B) (hf : ∀ x, |f x|≤B) (x : E d) :
    |compactChartPush T f x|≤B := by
  by_cases hx : x∈T.cell
  · rw [compactChartPush_on_cell T f hx]
    exact hf _
  · simpa only [compactChartPush_outside T f hx,abs_zero] using hB

/-- The actual compact Lipschitz H01 element, with its literal physical
value and actual classical gradient as the L2 representatives. -/
def compactChartH01 (T : MappedCell d) {L : ℝ}
    (hT : ClosedCellBiLipschitz T L)
    (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
    {f : E d → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f)
    (hs : HasCompactSupport f) (hin : tsupport f⊆interior T.refCell)
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : interior T.cell⊆(Ω : Set (E d))) : H01 Ω :=
  compactSourceH01 (compactChartPush_lipschitz T hT hF hf hin)
    (compactChartPush_compact T hs hin) Ω
    ((compactChartPush_support_interior T hF hs hin).trans hΩ)

theorem compactChartH01_value_ae (T : MappedCell d) {L : ℝ}
    (hT : ClosedCellBiLipschitz T L)
    (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
    {f : E d → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f)
    (hs : HasCompactSupport f) (hin : tsupport f⊆interior T.refCell)
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : interior T.cell⊆(Ω : Set (E d))) :
    (H01_value Ω (compactChartH01 T hT hF hf hs hin Ω hΩ) : E d → ℝ)
      =ᵐ[volume] compactChartPush T f :=
  MemLp.coeFn_toLp ((compactChartPush_lipschitz T hT hF hf hin).continuous.memLp_of_hasCompactSupport (compactChartPush_compact T hs hin))

/-- Genuine AE chain rule on the actual physical interior. Exceptional
sets for the reference function are pulled through the literal chart by
Lipschitz null transport, then intersected with inverse Rademacher data. -/
theorem compactChartPush_gradient_ae (T : MappedCell d) {L : ℝ}
    (hT : ClosedCellBiLipschitz T L) {f : E d → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) :
    gradient (compactChartPush T f) =ᵐ[volume.restrict (interior T.cell)]
      (fun x => (fderiv ℝ T.inverse x).adjoint (gradient f (T.inverse x))) := by
  have hdf : ∀ᵐ y ∂volume.restrict T.refCell, DifferentiableAt ℝ f y :=
    ae_restrict_of_ae (hf.ae_differentiableAt (μ := volume))
  have hdfPhysical := (closedCell_ae_inverse T hT hdf).filter_mono
    (ae_mono (Measure.restrict_mono_set volume interior_subset))
  have hdg := (closedCell_ae_inverse_differentiable T hT).filter_mono
    (ae_mono (Measure.restrict_mono_set volume interior_subset))
  filter_upwards [hdfPhysical,hdg,ae_restrict_mem isOpen_interior.measurableSet]
    with x hfx hgx hx
  have heq : compactChartPush T f =ᶠ[𝓝 x] f ∘ T.inverse := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
    exact compactChartPush_on_cell T f hy
  have hderiv := (hfx.hasFDerivAt.comp x (hgx hx).hasFDerivAt).congr_of_eventuallyEq heq
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left,hderiv.fderiv,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left,inner_gradient_left]

/-- The constructed physical H01 gradient has the exact same AE chain
rule; it is not a formal field merely assigned to the pushed value. -/
theorem compactChartH01_gradient_ae (T : MappedCell d) {L : ℝ}
    (hT : ClosedCellBiLipschitz T L)
    (hF : MapsTo T.forward (interior T.refCell) (interior T.cell))
    {f : E d → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f)
    (hs : HasCompactSupport f) (hin : tsupport f⊆interior T.refCell)
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : interior T.cell⊆(Ω : Set (E d))) :
    (H01_gradient Ω (compactChartH01 T hT hF hf hs hin Ω hΩ) : E d → E d)
      =ᵐ[volume.restrict (interior T.cell)]
        (fun x => (fderiv ℝ T.inverse x).adjoint (gradient f (T.inverse x))) :=
  Filter.EventuallyEq.trans (ae_restrict_of_ae (compactSourceH01_gradient_ae
    (compactChartPush_lipschitz T hT hF hf hin) (compactChartPush_compact T hs hin) Ω
    ((compactChartPush_support_interior T hF hs hin).trans hΩ)))
      (compactChartPush_gradient_ae T hT hf)

end RitzPk.Completion.Geometry.Host
