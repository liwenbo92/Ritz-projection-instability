import RitzPk.Completion.Geometry.FixedGridHierarchy
import RitzPk.Completion.Core.CompatibleNodalError

/-!
# Actual raw-grid interpolation inside the canonical fixed hierarchy

The raw grids keep the original nonlinear inverse functions literally.
Their genuine fixed realizations provide the physical nodal H01 field.
The canonical grids have the same physical cells and affine changes of
reference variables, giving an actual full-space inclusion, not a new
approximation premise. Raw cell reference shapes are bounded uniformly
before the dyadic level, while their diameters tend to zero.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.FixedGrid
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Set Metric MeasureTheory Filter
open scoped Classical BigOperators Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- The original chart bound, original inverse, complete faces and exact
boundary fitting give a genuine realization at each raw resolution. -/
def rawRealization (R : FixedRealization D) (N : ℕ) (hN : 0 < N) : FixedRealization D where
  mesh := rawMesh R N hN
  faceToFace := raw_faceToFace R N hN
  compatible := raw_compatibleMaps R N hN
  boundaryFitted := raw_boundaryFitted R N hN
  chartBound i := R.chartBound (rawParent R N hN i)
  chartBiLipschitz := raw_biLipschitz R N hN

/-- The exact original inverse function is retained on every raw cell. -/
theorem raw_inverse (R : FixedRealization D) (N : ℕ) (hN : 0 < N)
    (i : Fin (rawMesh R N hN).n) :
    ((rawMesh R N hN).T i).inverse = (R.mesh.T (rawParent R N hN i)).inverse := rfl

theorem raw_forward (R : FixedRealization D) (N : ℕ) (hN : 0 < N)
    (i : Fin (rawMesh R N hN).n) :
    ((rawMesh R N hN).T i).forward = (R.mesh.T (rawParent R N hN i)).forward := rfl

/-- Every point of a prescribed old cell is covered by one of its own
actual fine reference cells, not merely by an unspecified mesh cell. -/
theorem exists_raw_cell_with_parent (R : FixedRealization D) (N : ℕ) (hN : 0 < N)
    (i : Fin R.mesh.n) {x : E d} (hx : x ∈ (R.mesh.T i).cell) :
    ∃ a : Fin (rawMesh R N hN).n,
      rawParent R N hN a=i ∧ x∈((rawMesh R N hN).T a).cell := by
  have hξ := (R.mesh.T i).mapsInverse hx
  rw [← referenceCover R.mesh i N hN] at hξ
  obtain ⟨s,hs⟩ := mem_iUnion.mp hξ
  let a : Index R.mesh N hN := ⟨i,s⟩
  refine ⟨enumeration R.mesh N hN a,?_,?_⟩
  · simp only [rawParent,Equiv.symm_apply_apply,a]
  · change x ∈ (cell R.mesh N hN
      ((enumeration R.mesh N hN).symm (enumeration R.mesh N hN a))).cell
    rw [Equiv.symm_apply_apply]
    exact ⟨(R.mesh.T i).inverse x,hs,(R.mesh.T i).rightInverse hx⟩

/-- The actual reference affine equivalence provides full Pk inclusion
from raw degrees to the canonical stage on the identical physical mesh. -/
def rawToNormalSubdivision (R : FixedRealization D) (N : ℕ) (hN : 0 < N)
    (k l : ℕ) (hkl : k ≤ l) :
    MappedSubdivision (fun _ => k) (rawMesh R N hN).T
      (fun _ => l) (normalMesh R N hN).T :=
  mappedSubdivisionOfUnchangedMaps _ _ _ _ (fun i => i)
    (fun i => (normalizingEquiv R.mesh N hN
      ((enumeration R.mesh N hN).symm i)).toAffineMap)
    (fun i => (Host.reparametrizeCell_parent (cell R.mesh N hN
      ((enumeration R.mesh N hN).symm i))
      (normalizingEquiv R.mesh N hN ((enumeration R.mesh N hN).symm i))).1.mapsTo)
    (fun _ _ _ => rfl) (fun _ => hkl)

theorem raw_fullSpace_le_normal (R : FixedRealization D) (N : ℕ) (hN : 0 < N)
    (k l : ℕ) (hkl : k ≤ l) :
    ((rawMesh R N hN).pkStage k).V ≤ ((normalMesh R N hN).pkStage l).V :=
  (rawToNormalSubdivision R N hN k l hkl).fullSpace_le D

/-- Actual reference bounds for every raw cell. The constants are chosen
from the original finite realization before any level or cell index. -/
theorem raw_reference_bounds (hd : 0 < d) (R : FixedRealization D) :
    ∃ b κ : ℝ, 0 < b ∧ 0 < κ ∧
      ∀ (N : ℕ) (hN : 0 < N) (i : Fin (rawMesh R N hN).n),
        diam ((rawMesh R N hN).T i).refCell ≤ b*(N : ℝ)⁻¹ ∧
        0 < physicalInradius ((rawMesh R N hN).T i).refCell ∧
        diam ((rawMesh R N hN).T i).refCell /
          physicalInradius ((rawMesh R N hN).T i).refCell ≤ κ := by
  obtain ⟨a,b,κ,ha,hb,hκ,hbounds⟩ := reference_bounds hd R.mesh
  exact ⟨b,κ,hb,hκ,fun N hN i =>
    ⟨(hbounds N hN ((enumeration R.mesh N hN).symm i)).2.2.1,
      (hbounds N hN ((enumeration R.mesh N hN).symm i)).2.2.2.1,
      (hbounds N hN ((enumeration R.mesh N hN).symm i)).2.2.2.2⟩⟩

def rawDyadic (R : FixedRealization D) (j : ℕ) : FixedRealization D :=
  rawRealization R (2^j) (pow_pos (by norm_num : (0 : ℕ)<2) j)

theorem rawDyadic_maxDiameter_tendsto (hd : 0 < d) (R : FixedRealization D) :
    Tendsto (fun j => (rawDyadic R j).mesh.maxDiameter) atTop (𝓝 0) := by
  have he : (fun j => (rawDyadic R j).mesh.maxDiameter) =
      (fun j => (dyadicMesh R j).maxDiameter) := by
    funext j
    exact (normalMesh_extrema R (2^j) (pow_pos (by norm_num : (0 : ℕ)<2) j)).2.symm
  rw [he]
  exact dyadic_maxDiameter_tendsto hd R

theorem rawDyadic_fullSpace_le (R : FixedRealization D) (k : ℕ) (hk : 1 ≤ k) (j : ℕ) :
    (((rawDyadic R j).mesh).pkStage 1).V ≤ ((dyadicMesh R j).pkStage k).V :=
  raw_fullSpace_le_normal R (2^j) (pow_pos (by norm_num : (0 : ℕ)<2) j) 1 k hk

/-- Any selected cell sequence has the same actual shrinking reference
scale. The selection is only a pointwise proof device. -/
theorem rawDyadic_reference_diameter_tendsto (hd : 0 < d) (R : FixedRealization D)
    (i : ∀ j, Fin (rawDyadic R j).mesh.n) :
    Tendsto (fun j => diam (((rawDyadic R j).mesh).T (i j)).refCell) atTop (𝓝 0) := by
  obtain ⟨b,κ,hb,hκ,hbound⟩ := raw_reference_bounds hd R
  have hp : Tendsto (fun j : ℕ => (2 : ℝ)⁻¹^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  have hupper (j : ℕ) : diam (((rawDyadic R j).mesh).T (i j)).refCell ≤
      b*(2 : ℝ)⁻¹^j := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,inv_pow] using!
      (hbound (2^j) (pow_pos (by norm_num : (0 : ℕ)<2) j) (i j)).1
  apply squeeze_zero (fun _ => diam_nonneg) hupper
  simpa only [mul_zero] using hp.const_mul b

end RitzPk.Completion.Geometry.FixedGrid
