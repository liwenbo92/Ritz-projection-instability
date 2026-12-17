import RitzPk.Completion.Geometry.FixedGridNormalization
import RitzPk.Completion.Geometry.OrderedGridParents

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.FixedGrid
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement Set Filter
open FixedChart
open scoped Classical Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

local instance hierarchyGridLabelFintype (N : ℕ) (hN : 0 < N) :
    Fintype (OrderedGridCellLabel d N hN) := by
  unfold OrderedGridCellLabel
  exact Fintype.ofFinite _

def gridLabel (M : MappedMesh D) (N : ℕ) (hN : 0 < N) (a : Index M N hN) :
    OrderedGridCellLabel d N hN := Classical.choose (carrier_eq_grid_hull M N hN a)

theorem gridLabel_hull (M : MappedMesh D) (N : ℕ) (hN : 0 < N) (a : Index M N hN) :
    carrier M N hN a = affineBasisHull (bases M a.1 N hN (gridLabel M N hN a)) :=
  Classical.choose_spec (carrier_eq_grid_hull M N hN a)

def parentIndex (M : MappedMesh D) (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (a : Index M (n*m) (Nat.mul_pos hn hm)) : Index M n hn :=
  ⟨a.1, basisTopIndex (bases M a.1 n hn)
    (macroGridBases_inter (orderedReferenceBasis M a.1) n hn)
    (OrderedGridParents.coarseLabel hn hm (gridLabel M (n*m) (Nat.mul_pos hn hm) a))⟩

@[simp] theorem parentIndex_original (M : MappedMesh D) (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (a : Index M (n*m) (Nat.mul_pos hn hm)) : (parentIndex M n m hn hm a).1 = a.1 := rfl

theorem carrier_subset_parent (M : MappedMesh D) (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (a : Index M (n*m) (Nat.mul_pos hn hm)) :
    carrier M (n*m) (Nat.mul_pos hn hm) a ⊆ carrier M n hn (parentIndex M n m hn hm a) := by
  rw [gridLabel_hull]
  change affineBasisHull (bases M a.1 (n*m) (Nat.mul_pos hn hm)
      (gridLabel M (n*m) (Nat.mul_pos hn hm) a)) ⊆
    simplicialTopCellHull (referenceMesh M a.1 n hn).complex
      (basisTopIndex (bases M a.1 n hn)
        (macroGridBases_inter (orderedReferenceBasis M a.1) n hn)
        (OrderedGridParents.coarseLabel hn hm (gridLabel M (n*m) (Nat.mul_pos hn hm) a)))
  erw [basisTopIndex_hull]
  exact OrderedGridParents.macro_fine_subset_coarse (orderedReferenceBasis M a.1)
    hn hm (gridLabel M (n*m) (Nat.mul_pos hn hm) a)

def normalParent (R : FixedRealization D) (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (i : Fin (normalMesh R (n*m) (Nat.mul_pos hn hm)).n) : Fin (normalMesh R n hn).n :=
  enumeration R.mesh n hn (parentIndex R.mesh n m hn hm
    ((enumeration R.mesh (n*m) (Nat.mul_pos hn hm)).symm i))

def normalReference (R : FixedRealization D) (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (i : Fin (normalMesh R (n*m) (Nat.mul_pos hn hm)).n) : E d →ᵃ[ℝ] E d :=
  let a := (enumeration R.mesh (n*m) (Nat.mul_pos hn hm)).symm i
  (normalizingEquiv R.mesh n hn (parentIndex R.mesh n m hn hm a)).symm.toAffineMap.comp
    (normalizingEquiv R.mesh (n*m) (Nat.mul_pos hn hm) a).toAffineMap

theorem normalReference_into (R : FixedRealization D) (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (i : Fin (normalMesh R (n*m) (Nat.mul_pos hn hm)).n) :
    MapsTo (normalReference R n m hn hm i) ((normalMesh R (n*m) (Nat.mul_pos hn hm)).T i).refCell
      ((normalMesh R n hn).T (normalParent R n m hn hm i)).refCell := by
  intro x hx
  let a := (enumeration R.mesh (n*m) (Nat.mul_pos hn hm)).symm i
  let b := parentIndex R.mesh n m hn hm a
  let A := normalizingEquiv R.mesh (n*m) (Nat.mul_pos hn hm) a
  let B := normalizingEquiv R.mesh n hn b
  have hxA : A x ∈ carrier R.mesh (n*m) (Nat.mul_pos hn hm) a :=
    (Host.reparametrizeCell_parent (cell R.mesh (n*m) (Nat.mul_pos hn hm) a) A).1.mapsTo hx
  have hxB : A x ∈ carrier R.mesh n hn b := carrier_subset_parent R.mesh n m hn hm a hxA
  change B.symm (A x) ∈ (normalCell R.mesh n hn
    ((enumeration R.mesh n hn).symm (enumeration R.mesh n hn b))).refCell
  rw [Equiv.symm_apply_apply]
  exact ⟨A x, hxB, rfl⟩

theorem normalReference_unchanged (R : FixedRealization D) (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (i : Fin (normalMesh R (n*m) (Nat.mul_pos hn hm)).n) :
    EqOn ((normalMesh R (n*m) (Nat.mul_pos hn hm)).T i).forward
      (((normalMesh R n hn).T (normalParent R n m hn hm i)).forward ∘ normalReference R n m hn hm i)
      ((normalMesh R (n*m) (Nat.mul_pos hn hm)).T i).refCell := by
  intro x hx
  let a := (enumeration R.mesh (n*m) (Nat.mul_pos hn hm)).symm i
  let b := parentIndex R.mesh n m hn hm a
  let A := normalizingEquiv R.mesh (n*m) (Nat.mul_pos hn hm) a
  let B := normalizingEquiv R.mesh n hn b
  change (R.mesh.T a.1).forward (A x) =
    (normalCell R.mesh n hn ((enumeration R.mesh n hn).symm
      (enumeration R.mesh n hn b))).forward (B.symm (A x))
  rw [Equiv.symm_apply_apply]
  change (R.mesh.T a.1).forward (A x) = (R.mesh.T b.1).forward (B (B.symm (A x)))
  rw [B.apply_symm_apply]
  rfl

/-- Whole reference restriction and exact full mapped-Pk inclusion
between the actual meshes at divisible resolutions. -/
def normalSubdivision (R : FixedRealization D) (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (k : ℕ) :
    MappedSubdivision (fun _ => k) (normalMesh R n hn).T
      (fun _ => k) (normalMesh R (n*m) (Nat.mul_pos hn hm)).T :=
  mappedSubdivisionOfUnchangedMaps _ _ _ _ (normalParent R n m hn hm)
    (normalReference R n m hn hm) (normalReference_into R n m hn hm)
    (normalReference_unchanged R n m hn hm) (fun _ => le_rfl)

theorem normal_fullSpace_le (R : FixedRealization D) (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (k : ℕ) :
    ((normalMesh R n hn).pkStage k).V ≤
      ((normalMesh R (n*m) (Nat.mul_pos hn hm)).pkStage k).V :=
  (normalSubdivision R n m hn hm k).fullSpace_le D

def dyadicMesh (R : FixedRealization D) (j : ℕ) : MappedMesh D :=
  normalMesh R (2^j) (pow_pos (by norm_num : (0 : ℕ) < 2) j)

def dyadicFixedRefinement (R : FixedRealization D) (j : ℕ) : FixedRefinement R (dyadicMesh R j) :=
  normalFixedRefinement R (2^j) (pow_pos (by norm_num : (0 : ℕ) < 2) j)

def dyadicSubdivision (R : FixedRealization D) (j k : ℕ) :
    MappedSubdivision (fun _ => k) (dyadicMesh R j).T (fun _ => k) (dyadicMesh R (j+1)).T := by
  have step (m : ℕ) (hm : 0 < m) (he : m = 2^j*2) :
      MappedSubdivision (fun _ => k) (dyadicMesh R j).T (fun _ => k) (normalMesh R m hm).T := by
    subst m
    exact normalSubdivision R (2^j) 2 (pow_pos (by norm_num : (0 : ℕ) < 2) j) (by norm_num) k
  exact step (2^(j+1)) (by positivity) (pow_succ _ _)

theorem dyadic_fullSpace_mono (R : FixedRealization D) (k : ℕ) :
    Monotone (fun j => (show Submodule ℝ (H01 D) from ((dyadicMesh R j).pkStage k).V)) := by
  apply monotone_nat_of_le_succ
  intro j
  exact (dyadicSubdivision R j k).fullSpace_le D

/-- The complete original-map hierarchy has genuine uniform physical
shape, canonical-reference normalized charts, and two actual size bounds.
All constants precede the level. -/
theorem dyadic_uniform_bounds (hd : 0 < d) (R : FixedRealization D) :
    ∃ a b κ L : ℝ, 0 < a ∧ 0 < b ∧ 0 < κ ∧ 0 < L ∧
      ∀ j : ℕ, (dyadicMesh R j).ShapeBound κ ∧ (dyadicMesh R j).MetricBounds L ∧
        a * (2 : ℝ)⁻¹^j ≤ (dyadicMesh R j).minDiameter ∧
        (dyadicMesh R j).maxDiameter ≤ b * (2 : ℝ)⁻¹^j := by
  obtain ⟨a, b, κ, L, ha, hb, hκ, hL, hfamily⟩ := normal_uniform_refinements hd R
  refine ⟨a, b, κ, L, ha, hb, hκ, hL, ?_⟩
  intro j
  have h := hfamily (2^j) (pow_pos (by norm_num : (0 : ℕ) < 2) j)
  simpa only [dyadicMesh, Nat.cast_pow, Nat.cast_ofNat, inv_pow] using h.2

theorem dyadic_maxDiameter_tendsto (hd : 0 < d) (R : FixedRealization D) :
    Tendsto (fun j => (dyadicMesh R j).maxDiameter) atTop (nhds 0) := by
  obtain ⟨a, b, κ, L, ha, hb, hκ, hL, hbounds⟩ := dyadic_uniform_bounds hd R
  have hpow : Tendsto (fun j : ℕ => (2 : ℝ)⁻¹^j) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
  apply squeeze_zero (fun j => ((diameters_pos hd (dyadicMesh R j)).2).le)
    (fun j => (hbounds j).2.2.2)
  simpa only [mul_zero] using hpow.const_mul b

end RitzPk.Completion.Geometry.FixedGrid
