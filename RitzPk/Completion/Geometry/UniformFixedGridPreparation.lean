import RitzPk.Completion.Geometry.NormalizedChartImages
import RitzPk.Completion.Geometry.UniformFixedReferenceGrids
import RitzPk.Completion.Geometry.FixedGridHierarchy

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

namespace RitzPk.Completion.Geometry.FixedGrid
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open FixedChart NormalizedReference
open scoped Classical

variable {d : ℕ}

/-- Every literal physical fine cell has size comparable to its actual
original parent diameter divided by the resolution. The constants do
not depend on the particular normalized original realization. -/
theorem exists_uniform_physical_bounds (hd : 0 < d)
    (L κ : ℝ) (hL : 0 < L) (hκ : 0 < κ) :
    ∃ a b κp : ℝ, 0 < a ∧ 0 < b ∧ 0 < κp ∧
      ∀ (D : TopologicalSpace.Opens (E d)) (R : FixedRealization D),
        R.mesh.MetricBounds L → R.mesh.ShapeBound κ →
        ∀ (N : ℕ) (hN : 0 < N) (s : Index R.mesh N hN),
          a * (N : ℝ)⁻¹ * diam (R.mesh.T s.1).cell ≤ diam (cell R.mesh N hN s).cell ∧
          diam (cell R.mesh N hN s).cell ≤ b * (N : ℝ)⁻¹ * diam (R.mesh.T s.1).cell ∧
          0 < physicalInradius (cell R.mesh N hN s).cell ∧
          diam (cell R.mesh N hN s).cell /
            physicalInradius (cell R.mesh N hN s).cell ≤ κp := by
  obtain ⟨ar,br,κr,har,hbr,hκr,href⟩ := exists_uniform_reference_bounds hd L κ hL hκ
  refine ⟨ar/L,L*br,2*L^2*κr,div_pos har hL,mul_pos hL hbr,by positivity,?_⟩
  intro D R hmetric hshape N hN s
  let H := diam (R.mesh.T s.1).cell
  have hH : 0 < H := cell_diameter_pos hd R.mesh s.1
  have hRef := href D R.mesh hmetric hshape N hN s
  have hsize := image_diameter_bounds_of_two_constants (R.mesh.T s.1)
    (div_pos hH hL) (mul_pos hL hH) (hmetric.2 s.1)
    (carrier_subset R.mesh N hN s) (carrier_compact R.mesh N hN s)
  have hphysical := image_shape_bound_of_two_constants hd R s.1
    (div_pos hH hL) (mul_pos hL hH) hκr (hmetric.2 s.1)
    (carrier_subset R.mesh N hN s) (carrier_compact R.mesh N hN s)
    hRef.1 hRef.2.2.2.1 hRef.2.2.2.2
  refine ⟨?_,?_,hphysical.1,?_⟩
  · change (ar/L)*(N : ℝ)⁻¹*H ≤
      diam ((R.mesh.T s.1).forward '' carrier R.mesh N hN s)
    calc
      _ = (H/L)*(ar*(N : ℝ)⁻¹) := by ring
      _ ≤ (H/L)*diam (carrier R.mesh N hN s) :=
        mul_le_mul_of_nonneg_left hRef.2.1 (div_pos hH hL).le
      _ ≤ _ := hsize.1
  · change diam ((R.mesh.T s.1).forward '' carrier R.mesh N hN s) ≤
      (L*br)*(N : ℝ)⁻¹*H
    calc
      _ ≤ (L*H)*diam (carrier R.mesh N hN s) := hsize.2
      _ ≤ (L*H)*(br*(N : ℝ)⁻¹) :=
        mul_le_mul_of_nonneg_left hRef.2.2.1 (mul_pos hL hH).le
      _ = _ := by ring
  · have hcancel : (2*(L*H)/(H/L))*κr = 2*L^2*κr := by
      field_simp [hL.ne',hH.ne'] <;> ring
    simpa only [hcancel] using! hphysical.2

/-- Canonical reparametrization uses the same literal physical cell.
The normalized constant L^2*Lr is independent of original physical
size, original catalogue member and later resolution. -/
theorem exists_uniform_normal_metric (hd : 0 < d)
    (L κ : ℝ) (hL : 0 < L) (hκ : 0 < κ) :
    ∃ Lp : ℝ, 0 < Lp ∧
      ∀ (D : TopologicalSpace.Opens (E d)) (R : FixedRealization D),
        R.mesh.MetricBounds L → R.mesh.ShapeBound κ →
        ∀ (N : ℕ) (hN : 0 < N), (normalMesh R N hN).MetricBounds Lp := by
  obtain ⟨ar,br,κr,har,hbr,hκr,href⟩ := exists_uniform_reference_bounds hd L κ hL hκ
  obtain ⟨Lr,hLr,hnorm⟩ := AffineSimplexNormalization.exists_uniform_normalization
    hd (canonicalBasis d) κr hκr
  let Lp := L^2*Lr
  have hLp : 0 < Lp := by dsimp only [Lp]; positivity
  refine ⟨Lp,hLp,?_⟩
  intro D R hmetric hshape N hN
  refine ⟨hLp,?_⟩
  intro i x hx y hy
  let s := (enumeration R.mesh N hN).symm i
  let A := normalizingEquiv R.mesh N hN s
  let H := diam (R.mesh.T s.1).cell
  let Hr := diam (carrier R.mesh N hN s)
  let Hp := diam (cell R.mesh N hN s).cell
  have hH : 0 < H := cell_diameter_pos hd R.mesh s.1
  have hRef := href D R.mesh hmetric hshape N hN s
  have hAffine := hnorm (fineBasis R.mesh N hN s)
    (by simpa only [fineBasis_hull] using hRef.2.2.2.1)
    (by simpa only [fineBasis_hull] using hRef.2.2.2.2) x y
  have hxA : A x ∈ carrier R.mesh N hN s :=
    (Host.reparametrizeCell_parent (cell R.mesh N hN s) A).1.mapsTo hx
  have hyA : A y ∈ carrier R.mesh N hN s :=
    (Host.reparametrizeCell_parent (cell R.mesh N hN s) A).1.mapsTo hy
  have hOld := hmetric.2 s.1 (A x) (carrier_subset R.mesh N hN s hxA)
    (A y) (carrier_subset R.mesh N hN s hyA)
  have hsize := image_diameter_bounds_of_two_constants (R.mesh.T s.1)
    (div_pos hH hL) (mul_pos hL hH) (hmetric.2 s.1)
    (carrier_subset R.mesh N hN s) (carrier_compact R.mesh N hN s)
  have hsizeUpper : Hp ≤ (L*H)*Hr := hsize.2
  have hsizeLower : H*Hr ≤ L*Hp := by
    have hdiv : (H*Hr)/L ≤ Hp := by
      simpa only [div_mul_eq_mul_div] using! hsize.1
    rw [mul_comm L Hp]
    exact (div_le_iff₀ hL).mp hdiv
  have hAffLower : (Hr/Lr)*dist x y ≤ dist (A x) (A y) := by
    simpa only [fineBasis_hull] using! hAffine.1
  have hAffUpper : dist (A x) (A y) ≤ Lr*Hr*dist x y := by
    simpa only [fineBasis_hull] using! hAffine.2
  constructor
  · change (Hp/Lp)*dist x y ≤
      dist ((R.mesh.T s.1).forward (A x)) ((R.mesh.T s.1).forward (A y))
    calc
      _ ≤ ((L*H*Hr)/Lp)*dist x y := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hsizeUpper hLp.le) dist_nonneg
      _ = (H/L)*((Hr/Lr)*dist x y) := by
        dsimp only [Lp]
        field_simp [hL.ne',hLr.ne'] <;> ring
      _ ≤ (H/L)*dist (A x) (A y) :=
        mul_le_mul_of_nonneg_left hAffLower (div_pos hH hL).le
      _ ≤ _ := hOld.1
  · change dist ((R.mesh.T s.1).forward (A x)) ((R.mesh.T s.1).forward (A y)) ≤
      Lp*Hp*dist x y
    calc
      _ ≤ (L*H)*dist (A x) (A y) := hOld.2
      _ ≤ (L*H)*(Lr*Hr*dist x y) :=
        mul_le_mul_of_nonneg_left hAffUpper (mul_pos hL hH).le
      _ = (L*Lr*dist x y)*(H*Hr) := by ring
      _ ≤ (L*Lr*dist x y)*(L*Hp) :=
        mul_le_mul_of_nonneg_left hsizeLower (by positivity)
      _ = Lp*Hp*dist x y := by dsimp only [Lp]; ring

/-- Genuine preparation at every integer resolution. Both estimates
use the actual old and prepared mesh extrema. All existing map, face,
compatibility and boundary fields come from normalFixedRefinement. -/
theorem exists_uniform_normal_refinements (hd : 0 < d)
    (L κ : ℝ) (hL : 0 < L) (hκ : 0 < κ) :
    ∃ a b κp Lp : ℝ, 0 < a ∧ 0 < b ∧ 0 < κp ∧ 0 < Lp ∧
      ∀ (D : TopologicalSpace.Opens (E d)) (R : FixedRealization D),
        R.mesh.MetricBounds L → R.mesh.ShapeBound κ →
        ∀ (N : ℕ) (hN : 0 < N),
          Nonempty (FixedRefinement R (normalMesh R N hN)) ∧
          (normalMesh R N hN).ShapeBound κp ∧
          (normalMesh R N hN).MetricBounds Lp ∧
          a * (N : ℝ)⁻¹ * R.mesh.minDiameter ≤ (normalMesh R N hN).minDiameter ∧
          (normalMesh R N hN).maxDiameter ≤ b * (N : ℝ)⁻¹ * R.mesh.maxDiameter := by
  obtain ⟨a,b,κp,ha,hb,hκp,hphysical⟩ := exists_uniform_physical_bounds hd L κ hL hκ
  obtain ⟨Lp,hLp,hmetric⟩ := exists_uniform_normal_metric hd L κ hL hκ
  refine ⟨a,b,κp,Lp,ha,hb,hκp,hLp,?_⟩
  intro D R hRmetric hRshape N hN
  have hbounds := hphysical D R hRmetric hRshape N hN
  have hextrema := raw_extrema_bounds R N hN (fun s =>
    ⟨(mul_le_mul_of_nonneg_left (cell_diameter_bounds R.mesh s.1).1
        (mul_nonneg ha.le (inv_nonneg.mpr (Nat.cast_nonneg N)))).trans (hbounds s).1,
      (hbounds s).2.1.trans (mul_le_mul_of_nonneg_left (cell_diameter_bounds R.mesh s.1).2
        (mul_nonneg hb.le (inv_nonneg.mpr (Nat.cast_nonneg N))))⟩)
  refine ⟨⟨normalFixedRefinement R N hN⟩,?_,hmetric D R hRmetric hRshape N hN,
    hextrema.1,hextrema.2⟩
  intro i
  exact (hbounds ((enumeration R.mesh N hN).symm i)).2.2

/-- One structural preparation bound precedes every catalogue member
and every original dyadic level. The output is the exact existing
dyadicMesh; no reindexing or replacement family is selected here. -/
theorem exists_uniform_dyadic_refinements (hd : 0 < d)
    (L κ : ℝ) (hL : 0 < L) (hκ : 0 < κ) :
    ∃ a b κp Lp : ℝ, 0 < a ∧ 0 < b ∧ 0 < κp ∧ 0 < Lp ∧
      ∀ (D : TopologicalSpace.Opens (E d)) (R : FixedRealization D),
        R.mesh.MetricBounds L → R.mesh.ShapeBound κ →
        ∀ j : ℕ,
          Nonempty (FixedRefinement R (dyadicMesh R j)) ∧
          (dyadicMesh R j).ShapeBound κp ∧ (dyadicMesh R j).MetricBounds Lp ∧
          a * (2 : ℝ)⁻¹^j * R.mesh.minDiameter ≤ (dyadicMesh R j).minDiameter ∧
          (dyadicMesh R j).maxDiameter ≤ b * (2 : ℝ)⁻¹^j * R.mesh.maxDiameter := by
  obtain ⟨a,b,κp,Lp,ha,hb,hκp,hLp,hfamily⟩ :=
    exists_uniform_normal_refinements hd L κ hL hκ
  refine ⟨a,b,κp,Lp,ha,hb,hκp,hLp,?_⟩
  intro D R hmetric hshape j
  simpa only [dyadicMesh,Nat.cast_pow,Nat.cast_ofNat,inv_pow] using
    hfamily D R hmetric hshape (2^j) (pow_pos (by norm_num : (0 : ℕ) < 2) j)

end RitzPk.Completion.Geometry.FixedGrid
