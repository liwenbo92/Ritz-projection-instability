import RitzPk.Completion.Public.QualitativeR64Cells
import RitzPk.Completion.Public.PrescribedProxy
import RitzPk.Completion.Geometry.IntrinsicLocalSupply
import RitzPk.Completion.Geometry.PersistentFixedRaw

/-!
# A surface hierarchy rooted at the actual glued reference mesh

Level zero is the supplied regular realization itself. Positive levels
are normalized dyadic refinements of this same realization. A normalized
dyadic mesh has separate copies of one canonical reference simplex. The
global glued reference complex is supplied by the initial realization.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.QualitativeFlow
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.FixedGrid
open Set Metric Filter
open scoped NNReal Classical Topology

variable {d : ℕ} {Ω U : TopologicalSpace.Opens (E d)}

namespace ProxyStart

private def stage (hd : 0 < d) (F : FixedRealization U) : ℕ → FixedRealization U
  | 0 => F
  | m+1 => SuppliedFamily.dyadicRealization hd F (m+1)

private def fixed (hd : 0 < d) (F : FixedRealization U) :
    ∀ m, FixedRefinement F (stage hd F m).mesh
  | 0 => (RitzPk.Completion.Geometry.PersistentFixed.RawSubdivision.refl F).fixedRefinement
  | m+1 => dyadicFixedRefinement F (m+1)

/-- The first step is a direct refinement of the original realization. -/
private def transition (hd : 0 < d) (F : FixedRealization U) :
    ∀ m, MappedSubdivision (fun _ => 1) (stage hd F m).mesh.T
      (fun _ => 1) (stage hd F (m+1)).mesh.T
  | 0 => (dyadicFixedRefinement F 1).subdivision 1
  | m+1 => dyadicSubdivision F (m+1) 1

private theorem fine (hd : 0 < d) (F : FixedRealization U) :
    Tendsto (fun m => (stage hd F m).mesh.maxDiameter) atTop (𝓝 0) := by
  apply (dyadic_maxDiameter_tendsto hd F).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  cases m with
  | zero => exact (lt_irrefl _ hm).elim
  | succ m => rfl

/-- Only the constants need to accommodate the unnormalized initial
level. All boundary interpolants are restrictions of the actual volume
nodal maps, including at the first transition. -/
theorem hierarchy (hd : 2 ≤ d) (hU : HasOneSidedLipschitzBoundary (U : Set (E d)))
    (R : BoundaryRegularRealization U 2) :
    ∃ Q : SurfaceP1Hierarchy U, Q.initial = R ∧ Q.mesh 0 = Q.initial.mesh ∧
      ∀ m, 0 < m → Q.mesh m = dyadicMesh Q.initial.toFixedRealization m := by
  have hd' : 0 < d := by omega
  let F := R.toFixedRealization
  let T := stage hd' F
  let M := fun m => (T m).mesh
  obtain ⟨a,b,κ,_,ha,hb,hκ,_,hdy⟩ := dyadic_uniform_bounds hd' F
  obtain ⟨κ₀,_,hzero⟩ := Intrinsic.finite_shape hd' F.mesh
  have hmin := (FixedChart.diameters_pos hd' F.mesh).1
  have hs : ∀ m i, min a F.mesh.minDiameter * heightScale m ≤ diam ((M m).T i).cell ∧
      diam ((M m).T i).cell ≤ max b F.mesh.maxDiameter * heightScale m := by
    intro m
    cases m with
    | zero =>
      intro i
      have h := FixedChart.cell_diameter_bounds F.mesh i
      simp only [heightScale,pow_zero,mul_one]
      exact ⟨(min_le_right _ _).trans h.1,h.2.trans (le_max_right _ _)⟩
    | succ j =>
      intro i
      have h := FixedChart.cell_diameter_bounds (dyadicMesh F (j+1)) i
      have hl : a * heightScale (j+1) ≤ (dyadicMesh F (j+1)).minDiameter := by
        simpa only [heightScale,one_div] using (hdy (j+1)).2.2.1
      have hu : (dyadicMesh F (j+1)).maxDiameter ≤ b * heightScale (j+1) := by
        simpa only [heightScale,one_div] using (hdy (j+1)).2.2.2
      have hp := (heightScale_pos (j+1)).le
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hp).trans (hl.trans h.1),
        (h.2.trans hu).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)⟩
  have hshape : ∀ m, (M m).ShapeBound (max κ κ₀) := by
    intro m
    cases m with
    | zero =>
      intro i
      exact ⟨(hzero i).1,(hzero i).2.trans (le_max_right _ _)⟩
    | succ j =>
      intro i
      have hi := (hdy (j+1)).1 i
      exact ⟨hi.1,hi.2.trans (le_max_left _ _)⟩
  let Q : SurfaceP1Hierarchy U := {
    initial := R
    mesh := M
    unchanged := fixed hd' F
    consecutive := transition hd' F
    boundary := fun m => (T m).boundaryFitted
    a := min a F.mesh.minDiameter
    b := max b F.mesh.maxDiameter
    shape := max κ κ₀
    a_pos := lt_min ha hmin
    b_pos := hb.trans_le (le_max_left _ _)
    shape_pos := hκ.trans_le (le_max_left _ _)
    sizes := hs
    shapes := hshape
    nodal := fun m => CompatibleNodal.interpolant (M m)
    nodalValues := fun m f i v _ => SurfaceGrid.nodal_value (T m) f i v
    affine := fun m => SurfaceGrid.nodal_trace (T m)
    reproduce := fun m => SurfaceGrid.reproduce hd hU (T m)
    contraction := fun m f g e _ => SurfaceGrid.contraction hd hU (T m) f g e
    nested := fun m => SurfaceGrid.nested hd hU (T m) (M (m+1)) (transition hd' F m)
    converges := SurfaceGrid.converges hd hU T (fine hd' F) }
  refine ⟨Q,rfl,rfl,?_⟩
  intro m hm
  cases m with
  | zero => exact (lt_irrefl _ hm).elim
  | succ m => rfl

/-- The volume extensions give pointwise derivatives on the entire
closed reference simplex. Compactness first bounds each derivative's
Lipschitz constant, then finiteness bounds the initial mesh. -/
theorem core (P : FixedFlowHeight Ω) (R : BoundaryRegularRealization P.proxy 2)
    (hR : CellwiseLift.Volume2 R) : ∃ D : ℝ, 0 < D ∧ ∀ i, Core P D (R.mesh.T i) := by
  have hl (i : Fin R.mesh.n) : ∃ L : ℝ≥0, LipschitzOnWith L
      (fderiv ℝ (R.mesh.T i).forward) (R.mesh.T i).refCell := by
    obtain ⟨e⟩ := hR i
    have h₁ : ContDiffOn ℝ 1 (fderiv ℝ (R.mesh.T i).forward) e.neighborhood :=
      e.regular.fderiv_of_isOpen e.neighborhood_open (by norm_num)
    have hloc : LocallyLipschitzOn (R.mesh.T i).refCell (fderiv ℝ (R.mesh.T i).forward) := by
      intro x hx
      obtain ⟨L,V,hV,hL⟩ :=
        (h₁.contDiffAt (e.neighborhood_open.mem_nhds (e.contains hx))).exists_lipschitzOnWith
      exact ⟨L,V,mem_nhdsWithin_of_mem_nhds hV,hL⟩
    exact hloc.exists_lipschitzOnWith_of_compact (Host.chart_ref_compact (R.mesh.T i))
  choose L hL using hl
  obtain ⟨C,hC⟩ := (finite_range (fun i => (L i : ℝ))).bddAbove
  refine ⟨max 1 C,one_pos.trans_le (le_max_left _ _),?_⟩
  intro i
  constructor
  · rw [R.mesh.cover]
    exact subset_iUnion (fun j => (R.mesh.T j).cell) i
  · intro x hx
    obtain ⟨e⟩ := hR i
    exact (e.regular.contDiffAt (e.neighborhood_open.mem_nhds
      (e.contains hx))).differentiableAt (by norm_num)
  · intro x hx y hy
    have hc : (L i : ℝ) ≤ max 1 C :=
      (hC (mem_range_self i)).trans (le_max_right _ _)
    rw [← dist_eq_norm]
    exact ((hL i).dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right hc dist_nonneg)

end ProxyStart

/-- The smooth proxy admits a genuine identity cell in its globally
glued realization. The primary flow and its hitting height stay fixed. -/
theorem proxy_grid_for (hd : 2 ≤ d) (P : FixedFlowHeight Ω) :
    ∃ (Q : SurfaceP1Hierarchy P.proxy) (D : ℝ), 0 < D ∧
      (∀ i, Core P D ((Q.mesh 0).T i)) ∧ (∃ i, (Q.mesh 0).WholeMapAffine i) ∧
      Q.mesh 0 = Q.initial.mesh ∧
      ∀ m, 0 < m → Q.mesh m = FixedGrid.dyadicMesh Q.initial.toFixedRealization m := by
  obtain ⟨R,hR,i,hi⟩ := intrinsic_C2_identity_host hd P.proxyBounded P.proxyNonempty
    (P.proxySmooth 2)
  obtain ⟨Q,hinit,hzero,hpos⟩ := ProxyStart.hierarchy hd
    (oneSided_lipschitz_of_C1 (P.proxySmooth 1)) R
  obtain ⟨D,hD,hcore⟩ := ProxyStart.core P R hR
  refine ⟨Q,D,hD,?_,?_,hzero,hpos⟩
  · rw [hzero,hinit]
    exact hcore
  · rw [hzero,hinit]
    exact ⟨i,AffineMap.id ℝ (E d),hi⟩

theorem proxy_grid (hd : 2 ≤ d) (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hne : (Ω : Set (E d)).Nonempty) (hLip : HasOneSidedLipschitzBoundary (Ω : Set (E d))) :
    ∃ (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy) (D : ℝ), 0 < D ∧
      (∀ i, Core P D ((Q.mesh 0).T i)) ∧ (∃ i, (Q.mesh 0).WholeMapAffine i) ∧
      Q.mesh 0 = Q.initial.mesh ∧
      ∀ m, 0 < m → Q.mesh m = FixedGrid.dyadicMesh Q.initial.toFixedRealization m := by
  have hd' : 0 < d := by omega
  obtain ⟨A⟩ := P18.roughGauge_exists hd' hΩ hne hLip
  obtain ⟨B⟩ := A.level_exists
  obtain ⟨P,_⟩ := fixed_flow_with_proxy hd' hΩ hne B
  exact ⟨P,proxy_grid_for hd P⟩

end RitzPk.Completion.Public.QualitativeFlow
